module

public import Game.MyNat.Addition

@[expose] public section

namespace MyNat

opaque mul : MyNat → MyNat → MyNat

/--
Multiplication on `ℕ` is defined through the axioms `mul_zero` and `mul_succ`.
-/
infixl:70 (name := myNatMul) (priority := high) " * " => MyNat.mul

macro_rules (kind := myNatMul) | `($x * $y) => `(binop% MyNat.mul $x $y)

@[MyNat_decide]
axiom mul_zero (a : MyNat) : a * 0 = 0

@[MyNat_decide]
axiom mul_succ (a b : MyNat) : a * (succ b) = a * b + a
