/-
Copyright 2026 Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Compile-time axiom, `Challenge` definition-body parity, and kernel `Expr` type
parity audit (`Challenge` vs `Solution`, zero incomplete proofs, zero `Lean.ofReduceBool`,
zero `Lean.ofReduceNat` across `Solution` and all `FormalOeisA402716.*` submodules).
-/
module

import all Solution
public meta import Lean.Util.CollectAxioms

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``OeisA402716.a_small_values,
    ``OeisA402716.mis_projection_lower_bound,
    ``OeisA402716.bollobas_cockayne_private_neighbor,
    ``OeisA402716.star_partition_connectivity_bound,
    ``OeisA402716.clique_with_leaves
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let envS := (← getEnv).setExporting false
  initSearchPath (← findSysroot)
  let envCRaw ← importModules #[
    { module := `Challenge, importAll := true }
  ] {} (loadExts := false)
  let envC := envCRaw.setExporting false

  let some chalModIdxC := envC.getModuleIdx? `Challenge
    | throwError "Missing module index for Challenge in Challenge environment"

  let mut localModIdxs : List ModuleIdx := []
  for modName in [`Solution, `FormalOeisA402716.Arithmetic, `FormalOeisA402716.Projection,
      `FormalOeisA402716.DominatingStar, `FormalOeisA402716.BitmaskBridge] do
    if let some idx := envS.getModuleIdx? modName then
      localModIdxs := idx :: localModIdxs

  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
    let some ciS := envS.find? thm
      | throwError m!"Missing {thm} in Solution environment"
    let some ciC := envC.find? thm
      | throwError m!"Missing {thm} in Challenge environment"
    if ciC.levelParams != ciS.levelParams then
      throwError m!"LevelParams mismatch for {thm}: {ciC.levelParams} vs {ciS.levelParams}"
    if !(ciC.type == ciS.type) then
      throwError m!"Kernel Expr type mismatch for {thm}:\nChallenge: {ciC.type}\nSolution:  {ciS.type}"

  let forbiddenBool := Name.mkStr2 "Lean" "ofReduceBool"
  let forbiddenNat := Name.mkStr2 "Lean" "ofReduceNat"
  for (nm, ciS) in envS.constants.toList do
    if let some idx := envS.getModuleIdxFor? nm then
      if localModIdxs.contains idx then
        let hasForbidden (e : Expr) : Bool :=
          e.foldConsts false fun c acc => acc || c == forbiddenBool || c == forbiddenNat
        let badT := hasForbidden ciS.type
        let badV := match ciS.value? (allowOpaque := true) with
          | some v => hasForbidden v
          | none => false
        if badT || badV then
          throwError m!"Forbidden Lean.ofReduceBool / Lean.ofReduceNat found in local constant {nm}"

  let mut checkedDefs : Nat := 0
  for (nm, ciC) in envC.constants.toList do
    let modIdx? := envC.getModuleIdxFor? nm
    if modIdx? == some chalModIdxC && !targets.contains nm && !(nm.toString.startsWith "_private.") then
      checkedDefs := checkedDefs + 1
      let some ciS := envS.find? nm
        | throwError m!"Missing Challenge constant in Solution: {nm}"
      if ciC.levelParams != ciS.levelParams then
        throwError m!"LevelParams mismatch on {nm}"
      if !(ciC.type == ciS.type) then
        throwError m!"Kernel type mismatch on {nm}"
      match ciC, ciS with
      | .defnInfo dvC, .defnInfo dvS =>
        if !(dvC.value == dvS.value) then
          throwError m!"Kernel definition-body mismatch on {nm}"
      | _, _ => pure ()

  logInfo m!"[AUDIT PASS] All 5 OeisA402716 theorems verified over stock Mathlib v4.36.0: exact Challenge/Solution kernel Expr type parity, {checkedDefs} Challenge definitions body-matched, zero Lean.ofReduceBool/ofReduceNat across all modules, and standard axioms only."

#check OeisA402716.clique_with_leaves
#print axioms OeisA402716.clique_with_leaves
