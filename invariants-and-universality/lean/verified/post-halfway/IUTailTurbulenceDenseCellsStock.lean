import IUTailTurbulenceMotionCoreStock
import IUTallTailClosedBankGenericStock

namespace InvariantsUniversality.MarkedFreeze.TailTurbulence
open Set Filter Function Topology TopologicalSpace MeasureTheory
open ClosedBankErgodicity
open Submeasure
open BorelCategory (sourceOrbit)
open scoped Classical Topology
noncomputable section
universe u v

variable {K : Type u} [Group K] [TopologicalSpace K] [PolishSpace K] [IsTopologicalGroup K]
variable {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MulAction K Y] [ContinuousSMul K Y]
variable {M : ExhaustionMass} {S : Set ℕ}

omit [PolishSpace K] [IsTopologicalGroup K] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] [ContinuousSMul K Y] in
theorem dense_tail_subgroup_orbit_cells (hS : SingletonTailSmall M S)
    {V : ℕ→OpenSubgroup K} {f : TailBits S→Y} (C : MotionCore V f (G:=TailGroup M))
    (i : ℕ) (x : TailBits S) (hx : x∈C.carrier)
    {O : Set (TailBits S)} (oO : IsOpen O) (hxO : x∈O) :
    ∃ U : Set (TailBits S),IsOpen U ∧ x∈U ∧ U⊆O ∧
      ∀ Q : Set (TailBits S),IsOpen Q→Q.Nonempty→Q⊆U→
        ∃ y∈Q,y∈C.carrier ∧ sourceOrbit (V i) (f x) (f y) := by
  let : PolishSpace Bool := PolishSpace.mk
  obtain ⟨N,W,oN,hxN,oW,h₁,hWin⟩ := C.window i x hx
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp (oW.mem_nhds h₁)
  obtain ⟨k,hk⟩ := tall_mass_eventually_small M hS ε hε
  obtain ⟨l,hl⟩ := exists_tailPrefix_subset x (oN.inter oO) ⟨hxN,hxO⟩
  let m := max k l
  let U := tailPrefix x m
  have oU : IsOpen U := tailPrefix_isOpen x m
  have hU : U⊆N∩O := fun _ hy=>hl (fun j hj=>hy j (hj.trans_le (le_max_right _ _)))
  let A : Set (TailBits S) := {y | y∈U ∧ y∈C.carrier ∧ sourceOrbit (V i) (f x) (f y)}
  have hxA : x∈A := ⟨tailPrefix_self x m,hx,(sourceOrbit (V i)).refl (f x)⟩
  have hStep (n : ℕ) (hn : n∈S) (hnm : m≤n) (z : TailBits S) (hz : z∈closure A) :
      singletonFlip M n • z∈closure A := by
    apply mem_closure_iff.mpr
    intro Q oQ hQ
    let e : TailBits S ≃ₜ TailBits S := Homeomorph.smul (singletonFlip M n)
    have oR : IsOpen ((fun z : TailBits S=>singletonFlip M n • z) ⁻¹' Q) :=
      oQ.preimage e.continuous
    obtain ⟨y,hyR,hyA⟩ := (mem_closure_iff.mp hz) _ oR hQ
    let D : Set (TailGroup M) := W∩((fun a : TailGroup M=>a • y) ⁻¹' (Q∩U))
    have oD : IsOpen D := oW.inter ((oQ.inter oU).preimage (continuous_id.smul continuous_const))
    have hFlipU : singletonFlip M n • y∈U := by
      intro j hj
      rw [singletonFlip_apply M S n,ite_eq_right (by omega : j.val≠n)]
      exact hyA.1 j hj
    have hFlipW : singletonFlip M n∈W := by
      apply hB
      change dist (singletonFlip M n) 1<ε
      rw [singletonFlip_dist_one]
      exact hk n hn ((le_max_left _ _).trans hnm)
    have hFlipD : singletonFlip M n∈D := ⟨hFlipW,hyR,hFlipU⟩
    have rG := inter_mem (C.orbit_visit y hyA.2.1) (hWin y (hU hyA.1).1 hyA.2.1)
    obtain ⟨g,hg,hgC,hgV⟩ := (dense_of_mem_residual rG).inter_open_nonempty D oD ⟨_,hFlipD⟩
    exact ⟨g • y,hg.2.1,⟨hg.2.2,hgC,(sourceOrbit (V i)).trans hyA.2.2 (hgV hg.1)⟩⟩
  have hClos (y : TailBits S) (hy : y∈U) : y∈closure A := by
    have hPatch : ∀ j : ℕ,bitPatch x y (m+j)∈closure A := by
      intro j
      induction j with
      | zero =>
        have he : bitPatch x y m=x := by
          funext j
          by_cases h : j.val<m
          · exact (ite_eq_left h).trans (hy j h)
          · exact ite_eq_right h
        simpa only [Nat.add_zero,he] using subset_closure hxA
      | succ j ih =>
        change bitPatch x y ((m+j)+1)∈closure A
        rcases bitPatch_step M x y (m+j) with e|⟨h,e⟩
        · rwa [e]
        · rw [e]
          exact hStep _ h (Nat.le_add_right _ _) _ ih
    have hm : Tendsto (fun j : ℕ=>m+j) atTop atTop :=
      tendsto_atTop_mono (fun j=>show j≤m+j by omega) tendsto_id
    exact isClosed_closure.mem_of_tendsto ((bitPatch_tendsto x y).comp hm) (Eventually.of_forall hPatch)
  refine ⟨U,oU,tailPrefix_self x m,hU.trans inter_subset_right,?_⟩
  intro Q oQ hQ hQU
  obtain ⟨y,hy⟩ := hQ
  obtain ⟨z,hzQ,hzA⟩ := (mem_closure_iff.mp (hClos y (hQU hy))) Q oQ hy
  exact ⟨z,hzQ,hzA.2.1,hzA.2.2⟩

end
end InvariantsUniversality.MarkedFreeze.TailTurbulence

#print axioms InvariantsUniversality.MarkedFreeze.TailTurbulence.dense_tail_subgroup_orbit_cells
