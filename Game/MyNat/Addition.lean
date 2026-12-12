module

public import Game.MyNat.Definition

@[expose] public section

namespace MyNat

opaque add : MyNat → MyNat → MyNat

/--
Addition on `ℕ` is defined through the axioms `add_zero` and `add_succ`.
-/
infixl:65 (name := myNatAdd) (priority := high) " + " => MyNat.add

macro_rules (kind := myNatAdd) | `($x + $y) => `(binop% MyNat.add $x $y)

/--
`add_zero a` is a proof of `a + 0 = a`.

`add_zero` is a `simp` lemma, because if you see `a + 0`
you usually want to simplify it to `a`.
-/
@[simp, MyNat_decide]
axiom add_zero (a : MyNat) : a + 0 = a

/--
If `a` and `d` are natural numbers, then `add_succ a d` is the proof that
`a + succ d = succ (a + d)`.
-/
@[MyNat_decide]
axiom add_succ (a d : MyNat) : a + (succ d) = succ (a + d)
