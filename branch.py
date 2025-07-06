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

    def merge(self, merge_func):
        if self.condition is not None:
            for branch in self.branches:
                branch.merge(merge_func)
            self.leaf_value = merge_func(self.condition, *(branch.leaf_value for branch in self.branches))
            self.condition = None
            self.branches = []

    def __str__(self):
        assert self.leaf_value is None or (self.condition is None and len(self.branches) == 0)
        if self.leaf_value is not None:
            return str(self.leaf_value)
        else:
            return str(self.condition) + ' ? [' + ', '.join(map(str, self.branches)) + ']'

class BranchExplorer:

    def __init__(self, ctx=None, max_size=None, max_height=None, merge_func=None):
        self.ctx = ctx
        self.max_size = max_size
        self.max_height = max_height
        self.merge_func = merge_func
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
            if self.merge_func is not None:
                self.branch.merge(self.merge_func)
        s.push()
        s.add(z3.Not(self.branch.condition))
        assert s.check() != z3.unsat
        self.branch = self.branch.add_branch()
        self.height += 1

    def collect(self, merge_func=None):
        assert self.finished
        if merge_func is not None:
            self.root.merge(merge_func)
        return self.root.leaf_value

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


class Module:

    @staticmethod
    def merge_func(condition, true_dict, false_dict):
        assert true_dict.keys() == false_dict.keys()
        merged = {}
        for key in true_dict.keys():
            true_val = BranchingSignal.extract(true_dict[key])
            false_val = BranchingSignal.extract(false_dict[key])
            assert (true_val is None) == (false_val is None)
            if true_val is None:
                merged[key] = None
            else:
                merged[key] = z3.simplify(z3.If(condition, true_val, false_val))
        return merged

    def __init__(self):
        self.ctx = z3.Context()
        self.explorer = BranchExplorer(ctx=self.ctx, merge_func=self.merge_func)
        self.signals = {}

    def add_signal(self, name):
        signal = BranchingSignal(z3.Bool(name, self.ctx), self.explorer)
        self.signals[name] = signal
        return signal

    def elaborate(self, func):
        ex = self.explorer
        ex.reset()
        while not ex.finished:
            for sig in self.signals.values():
                sig.next = None
            func()
            updates = {name: sig.next for name, sig in self.signals.items()}
            ex.resolve(updates)
        return ex.collect()


if __name__ == '__main__':
    
    m = Module()
    a, b, c, d = (m.add_signal(name) for name in ('a', 'b', 'c', 'd'))

    def dut():
        a.next, b.next, c.next = a, b, c
        if a:
            b.next = ~b
        if b:
            c.next = ~c

    print(m.elaborate(dut))

