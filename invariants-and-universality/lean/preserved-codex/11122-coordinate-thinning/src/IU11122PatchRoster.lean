import IU11122PatchFormula

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b μ S c η Z h f F A B T N' D E R H K u v w x y z g n : V.obj}

/-- A single internal map with product-valued rows has two internal
coordinate maps. The same input pair supplies both components. -/
theorem separate_patch_pairs (prod : V.Product A b T) (mg : V.Map g V.omega T) :
    ∃ E D, V.Map E V.omega A ∧ V.Map D V.omega b ∧
      ∀ n, V.mem n V.omega → V.app g n = V.ordered (V.app E n) (V.app D n) := by
  obtain ⟨r,rr⟩ := V.relate V.omega A (V.env g) (fun s =>
    ∃ w d, V.atPair (s 2) (s 0) w ∧ w = V.ordered (s 1) d) (by int16410)
  obtain ⟨t,rt⟩ := V.relate V.omega b (V.env g) (fun s =>
    ∃ w a, V.atPair (s 2) (s 0) w ∧ w = V.ordered a (s 1)) (by int16410)
  change V.Rel V.omega A r (fun n a => ∃ w d, V.atPair g n w ∧ w = V.ordered a d) at rr
  change V.Rel V.omega b t (fun n d => ∃ w a, V.atPair g n w ∧ w = V.ordered a d) at rt
  obtain ⟨E,me,left⟩ := select rr (by
    intro n mn
    have row := mg.2 _ mn
    obtain ⟨a,d,ma,_,eq⟩ := (prod _).mp row.1
    exact ⟨a,ma,_,d,row.2,eq⟩)
  obtain ⟨D,md,right⟩ := select rt (by
    intro n mn
    have row := mg.2 _ mn
    obtain ⟨a,d,_,mb,eq⟩ := (prod _).mp row.1
    exact ⟨d,mb,_,a,row.2,eq⟩)
  refine ⟨E,D,me,md,?_⟩
  intro n mn
  obtain ⟨w,d,nw,eq⟩ := left n mn
  obtain ⟨v,a,nv,eq'⟩ := right n mn
  have l := (map_at mg nw).trans eq
  have r := (map_at mg nv).trans eq'
  have same := (ordered_inj (M := V) (l.symm.trans r)).2
  rw [l,same]

/-- All coordinates use the fixed original source probability. A single
internal choice into P(S) × b collects the exact atoms and null patches. -/
theorem symbol_patch_roster (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (sub : V.sub Z S) (null : UniversallyNullOn V S c Z)
    (pr : Probability V.toSets X b μ) (map : V.Map F V.omega K)
    (meas : ∀ n, V.mem n V.omega → Meas V.toSets X b S c (V.app F n)) :
    ∃ E D, V.Map E V.omega (V.power S) ∧ V.Map D V.omega b ∧
      ∀ n, V.mem n V.omega → SymbolPatch V X b μ S c Z (V.app F n) (V.app E n) (V.app D n) := by
  obtain ⟨T,prod⟩ := V.cartesian (V.power S) b
  obtain ⟨r,rel⟩ := V.relate V.omega T
    (push F (push X (push b (push μ (push S (push c (push Z (V.env V.empty))))))))
    (fun s => PatchPair V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 0) (s 1))
    (dPatchPair V 5 6 7 8 9 10 11 12 0 1)
  change V.Rel V.omega T r (PatchPair V F X b μ S c Z V.empty) at rel
  obtain ⟨g,mg,sel⟩ := select rel (by
    intro n mn
    have mf := meas n mn
    obtain ⟨B,U,patch⟩ := symbol_patch hs rc sub null pr mf
    have mm := (prod _).mpr ⟨B,U,rc.1.1 _ patch.atoms_event,patch.event,rfl⟩
    exact ⟨_,mm,_,B,U,(map.2 _ mn).2,rfl,(patch_formula_iff hs rc pr mf).mpr patch⟩)
  obtain ⟨E,D,me,md,read⟩ := separate_patch_pairs prod mg
  refine ⟨E,D,me,md,?_⟩
  intro n mn
  obtain ⟨f,B,U,nf,pair,spec⟩ := sel n mn
  obtain ⟨left,right⟩ := ordered_inj (M := V) ((read n mn).symm.trans pair)
  apply (patch_formula_iff hs rc pr (meas n mn)).mp
  rw [map_at map nf,left,right]
  exact spec

end
end IU11122
