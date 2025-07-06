import textwrap
import weakref
import z3


class Tree:

    def __init__(self):
        self.condition = None
        self.branches = []
        self.parent = None
        self.leaf_value = None

    def add_branch(self):
        branch = Tree()
        self.branches.append(branch)
        branch.parent = weakref.ref(self)
        return branch

    def __str__(self):
        assert self.leaf_value is None or (self.condition is None and len(self.branches) == 0)
        if self.leaf_value is not None:
            return str(self.leaf_value)
        else:
            return str(self.condition) + ' ? [' + ', '.join(map(str, self.branches)) + ']'


class BranchExplorer:

    def __init__(self, ctx=None, max_size=None, max_height=None):
        self.ctx = ctx
        self.max_size = max_size
        self.max_height = max_height
        self.reset()

    def reset(self):
        self.root = Tree()
        self.branch = self.root
        self.finished = False
        self.size = 1
        self.height = 0
        self.solver = z3.Solver(ctx=self.ctx)

    def query(self, expression):
        assert not self.finished
        assert self.branch is not None
        assert len(self.branch.branches) == 0
        s = self.solver
        s.push()
        s.add(z3.Not(expression))
        can_be_false = s.check() != z3.unsat
        s.pop()
        s.push()
        s.add(expression)
        can_be_true = s.check() != z3.unsat
        assert can_be_true or can_be_false
        if can_be_true and can_be_false:
            self.branch.condition = expression
            self.branch = self.branch.add_branch()
            self.size += 1
            assert self.max_size is None or self.size <= self.max_size
            self.height += 1
            assert self.max_height is None or self.height <= self.max_height
            return True
        elif can_be_true:
            s.pop()
            return True
        else:
            s.pop()
            return False

    def resolve(self, value):
        assert not self.finished
        assert self.branch is not None
        assert len(self.branch.branches) == 0
        s = self.solver
        self.branch.leaf_value = value
        while True:
            if self.branch.parent is None:
                assert self.height == 0
                self.finished = True
                return
            s.pop()
            self.branch = self.branch.parent()
            self.height -= 1
            if len(self.branch.branches) == 1:
                break
            assert len(self.branch.branches) == 2
        s.push()
        s.add(z3.Not(self.branch.condition))
        assert s.check() != z3.unsat
        self.branch = self.branch.add_branch()
        self.height += 1


class BranchingSignal:

    def __init__(self, value, explorer):
        self.value = value
        self.explorer = explorer

    @staticmethod
    def extract(expr):
        return expr.value if isinstance(expr, BranchingSignal) else expr

    _wrap_unary = lambda method: lambda self: BranchingSignal(method(self.value), self.explorer)
    _wrap_binary = lambda method: lambda self, other: BranchingSignal(method(self.value, self.extract(other)), self.explorer)
    _wrap_reflected = lambda method: lambda self, other: BranchingSignal(method(self.extract(other), self.value), self.explorer)
    _wrap_string = lambda method: lambda self: method(self.value)

    __invert__ = _wrap_unary(z3.BoolRef.__invert__)
    __and__ = _wrap_binary(z3.BoolRef.__and__)
    __or__ = _wrap_binary(z3.BoolRef.__or__)
    __xor__ = _wrap_binary(z3.BoolRef.__xor__)
    __rand__ = _wrap_reflected(z3.BoolRef.__and__)
    __ror__ = _wrap_reflected(z3.BoolRef.__or__)
    __rxor__ = _wrap_reflected(z3.BoolRef.__xor__)
    __eq__ = _wrap_binary(z3.BoolRef.__eq__)
    __ne__ = _wrap_binary(z3.BoolRef.__ne__)
    __repr__ = _wrap_string(z3.BoolRef.__repr__)
    __str__ = _wrap_string(z3.BoolRef.__str__)
    
    del _wrap_unary, _wrap_binary, _wrap_reflected, _wrap_string

    def __bool__(self):
        return self.explorer.query(self.value)


class SignalEdge:

    def __init__(self, signal, edge):
        self.signal = signal
        self.edge = edge

    def __repr__(self):
        return f"SignalEdge({self.signal}, '{self.edge}')"


class Module:

    def __init__(self, name):
        self.name = name
        self.ctx = z3.Context()
        self.explorer = BranchExplorer(ctx=self.ctx)
        self.signals = {}
        self.inputs = set()
        self.outputs = set()
        self.driven = set()
        self.processes = []

    def add_signal(self, name):
        assert name not in self.signals
        signal = BranchingSignal(z3.Bool(name, self.ctx), self.explorer)
        self.signals[name] = signal
        signal.posedge = SignalEdge(signal, 'posedge')
        signal.negedge = SignalEdge(signal, 'negedge')
        return signal

    def mark_as_driven(self, name):
        assert name not in self.driven
        self.driven.add(name)

    def add_input(self, name):
        signal = self.add_signal(name)
        self.inputs.add(name)
        self.mark_as_driven(name)
        return signal

    def add_output(self, name):
        signal = self.add_signal(name)
        self.outputs.add(name)
        return signal

    def elaborate(self, func):
        ex = self.explorer
        ex.reset()
        while not ex.finished:
            for sig in self.signals.values():
                sig.next = None
            func()
            updates = {name: sig.next for name, sig in self.signals.items() if sig.next is not None}
            ex.resolve(updates)
        return ex.root

    @staticmethod
    def extract_driven(tree):
        assert (tree.leaf_value is None and len(tree.branches) == 2) or (tree.condition is None and len(tree.branches) == 0)
        if tree.leaf_value is not None:
            return tuple(tree.leaf_value.keys())
        else:
            true_keys = Module.extract_driven(tree.branches[0])
            false_keys = Module.extract_driven(tree.branches[1])
            assert true_keys == false_keys
            return true_keys

    def add_process(self, triggers, tree):
        for key in Module.extract_driven(tree):
            self.mark_as_driven(key)
        self.processes.append((triggers, tree))

    def sync(self, *triggers):
        assert len(triggers) > 0
        assert all(isinstance(trigger, SignalEdge) for trigger in triggers)
        def decorator(func):
            updates = self.elaborate(func)
            self.add_process(triggers, updates)
        return decorator

    def comb(self, func):
        updates = self.elaborate(func)
        self.add_process((), updates)

    @staticmethod
    def verilog_expr(expr):
        if isinstance(expr, bool):
            expr = z3.BoolVal(expr)
        elif isinstance(expr, int) and expr in (0, 1):
            expr = z3.BoolVal(expr)
        assert isinstance(expr, z3.BoolRef)
        kind = expr.kind()
        args = [Module.verilog_expr(ch) for ch in expr.children()]
        if kind == z3.Z3_OP_UNINTERPRETED:
            assert len(args) == 0
            return expr.decl()
        elif kind == z3.Z3_OP_FALSE:
            assert len(args) == 0
            return "1'b0"
        elif kind == z3.Z3_OP_TRUE:
            assert len(args) == 0
            return "1'b1"
        elif kind == z3.Z3_OP_NOT:
            assert len(args) == 1
            return f'(~{args[0]})'
        elif kind == z3.Z3_OP_AND:
            assert len(args) == 2
            return f'({args[0]} & {args[1]})'
        elif kind == z3.Z3_OP_OR:
            assert len(args) == 2
            return f'({args[0]} | {args[1]})'
        elif kind == z3.Z3_OP_XOR:
            assert len(args) == 2
            return f'({args[0]} ^ {args[1]})'
        elif kind == z3.Z3_OP_EQ:
            assert len(args) == 2
            return f'({args[0]} == {args[1]})'
        elif kind == z3.Z3_OP_DISTINCT:
            assert len(args) == 2
            return f'({args[0]} != {args[1]})'
        elif kind == z3.Z3_OP_ITE:
            assert len(args) == 2
            return f'({args[0]} ? {args[1]} : {args[2]})'
        else:
            return f'<UNIMPLEMENTED {expr}>'

    @staticmethod
    def verilog_tree(tree):
        assert tree.leaf_value is None or (tree.condition is None and len(tree.branches) == 0)
        if tree.leaf_value is not None:
            result = ''
            for signal, update in tree.leaf_value.items():
                update_verilog = Module.verilog_expr(BranchingSignal.extract(update))
                result += f'{signal} <= {update_verilog};\n'
            return result
        else:
            condition_verilog = Module.verilog_expr(BranchingSignal.extract(tree.condition))
            result = f'if ({condition_verilog}) begin\n'
            result += textwrap.indent(Module.verilog_tree(tree.branches[0]), '    ')
            result += f'end else begin\n'
            result += textwrap.indent(Module.verilog_tree(tree.branches[1]), '    ')
            result += 'end\n'
        return result

    def emit_verilog(self):
        assert all(sig in self.driven for sig in self.signals)
        regs = [sig for sig in self.signals if sig not in self.inputs and sig not in self.outputs]
        result = f'module {self.name} ('
        for sig in self.signals:
            is_input = sig in self.inputs
            is_output = sig in self.outputs
            assert not (is_input and is_output)
            if is_input or is_output:
                if not result.endswith('('):
                    result += ','
            if is_input:
                result += f'\n    input {sig}'
            elif is_output:
                result += f'\n    output reg {sig}'
        result += '\n    );\n\n'
        for sig in regs:
            result += f'reg {sig};\n'
        if regs:
            result += '\n'
        for triggers, tree in self.processes:
            if triggers:
                result += 'always_ff @('
                result += ', '.join(f'{trigger.edge} {trigger.signal}' for trigger in triggers)
                result += ') begin\n'
            else:
                result += 'always_comb begin\n'
            result += textwrap.indent(Module.verilog_tree(tree), '    ')
            result += 'end\n\n'
        result += 'endmodule\n'
        return result


if __name__ == '__main__':
    
    m = Module('test_module')
    clk = m.add_input('clk')
    rst_n = m.add_input('rst_n')
    a = m.add_signal('a')
    b = m.add_output('b')

    @m.sync(clk.posedge, rst_n.negedge)
    def update():
        if ~rst_n:
            a.next = False
        else:
            a.next = ~a

    @m.comb
    def assign():
        b.next = ~a

    print(m.emit_verilog())

