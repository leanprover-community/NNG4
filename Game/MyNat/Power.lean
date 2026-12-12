module
public import Game.MyNat.Multiplication

@[expose] public section

namespace MyNat
open MyNat

opaque pow : ℕ → ℕ → ℕ

/--
Power on `ℕ` is defined through the axioms `pow_zero` and `pow_succ`.
-/
infixr:80 (name := myNatPow) (priority := high) " ^ " => MyNat.pow

macro_rules (kind := myNatPow) | `($x ^ $y) => `(rightact% MyNat.pow $x $y)

@[MyNat_decide]
axiom pow_zero (m : ℕ) : m ^ 0 = 1

@[MyNat_decide]
axiom pow_succ (m n : ℕ) : m ^ (succ n) = m ^ n * m

end MyNat
