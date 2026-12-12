module

@[expose] public section

namespace MyNat

/--
Equality. `X = X` is proven by `rfl`.
-/
infixl:65 (name := myNatEq) (priority := high) " = " => Eq

macro_rules (kind := myNatEq) | `($x = $y) => `(binop% Eq $x $y)

/--
Equality. `X = X` is proven by `rfl`.
-/
infixl:65 (name := myNatNe) (priority := high) " ≠ " => Ne

macro_rules (kind := myNatNe) | `($x ≠ $y) => `(binop% Ne $x $y)
