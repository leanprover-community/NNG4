/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file `licenses/LICENSE_LEAN4_APACHE`.
Authors: Leonardo de Moura

Copied and modified from Lean core (`Lean/Elab/Tactic/Rewrite.lean`).

Modifications by: Jon Eugster
-/

module

public meta import Mathlib.Lean.Expr.Basic
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.Rewrite

@[expose] public section

/-!
# Modified `rw`

Modify `rw` to work like `rewrite`.

This is mainly a copy of the implementation of `rewrite` in Lean core.
-/

namespace MyNat

open Lean.Meta Lean.Elab.Tactic Lean.Parser.Tactic

/--
Modified `rw` tactic. For this game, `rw` works exactly like `rewrite`.
-/
syntax (name := rewriteSeq) (priority := high) "rw" (config)? rwRuleSeq (location)? : tactic

@[tactic MyNat.rewriteSeq] meta def evalRewriteSeq : Tactic := fun stx => do
  let cfg ← elabRewriteConfig stx[1]
  let loc   := expandOptLocation stx[3]
  withRWRulesSeq stx[0] stx[2] fun symm term => do
    withLocation loc
      (rewriteLocalDecl term symm · cfg)
      (rewriteTarget term symm cfg)
      (throwTacticEx `rewrite · "did not find instance of the pattern in the current goal")

/--
Modified `nth_rw` tactic which works like `nth_rewrite`
-/
macro "nth_rw" c:optConfig ppSpace nums:(num)+ s:rwRuleSeq loc:(location)? : tactic => do
  `(tactic| rewrite $[$(getConfigItems c)]* (occs := .pos [$[$nums],*]) $s:rwRuleSeq $(loc)?)
