module

@[expose] public section

namespace MyNat

/--
Equality. `X = X` is proven by `rfl`.
-/
infix:50 (name := myNatEq) (priority := high) " = " => Eq

macro_rules (kind := myNatEq) | `($x = $y) => `(binrel% Eq $x $y)

/--
Inequality. `X ≠ Y` means the implication `X = Y → False`.
-/
infix:50 (name := myNatNe) (priority := high) " ≠ " => Ne

macro_rules (kind := myNatNe) | `($x ≠ $y) => `(binrel% Ne $x $y)
