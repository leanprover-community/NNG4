module

namespace MyNat

/--
Equality. `X = X` is proven by `rfl`.
-/
infixl:65 (name := myNatEq) (priority := high) " = " => Eq

macro_rules (kind := myNatEq) | `($x = $y) => `(binop% Eq $x $y)
