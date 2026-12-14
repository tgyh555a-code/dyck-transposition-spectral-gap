import Lean

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let names : List Name := [
    `Covariance, `Scalar, `Boundary, `AllSteps, `Coefficients, `Transfer,
    `Stars, `Induction, `ConcreteGraph, `Layers, `Potential, `Incidence,
    `Counting, `Weights, `Energy, `Moments, `Split, `TwinLayers,
    `TwinEnergy, `Mixture, `Shifted, `Clone, `Base, `Pairs,
    `RankTwo, `PairPotential, `Cells, `Witness, `Poisson, `GraphTheorem,
    `Schur, `FiniteData, `Case33, `Case43, `Case44, `Data44,
    `Laplacian, `Certified, `Resolvent, `SmallRanks, `GraphLower, `Sharp,
    `DyckWords]
  let mut datas := []
  for name in names do
    let (data, _) ← readModuleData (← findOLean name)
    datas := data :: datas
  let dataList := datas.reverse
  let imports := (dataList.flatMap fun data => data.imports.toList).filter
    fun item => !names.contains item.module
  let base ← importModules imports.toArray {} 0
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for data in dataList do
    for ci in data.constants do
      if ci.isAxiom && !ci.isUnsafe then
        throw <| IO.userError s!"Unexpected axiom {ci.name}"
      decls := decls.insert ci.name ci
  let checked ← base.replay decls
  let targets : List Name := [`DyckGraph.graph_lower, `DyckGraph.graph_gap,
    `DyckGraph.dyck_gap, `DyckGraph.proposal_gap]
  for name in targets do
    unless !base.contains name && checked.contains name do
      throw <| IO.userError s!"Kernel replay failed for {name}"
  let safe := decls.toList.filter fun (_, ci) => !ci.isUnsafe && !ci.isPartial
  IO.println s!"Kernel replay passed for {safe.length} declarations from {names.length} modules."
  IO.println "Replayed DyckGraph.graph_lower, graph_gap, dyck_gap and proposal_gap."
