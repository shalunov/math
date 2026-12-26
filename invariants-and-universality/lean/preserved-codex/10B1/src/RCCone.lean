import RCStatement
import RCSubst
open Set Function Filter MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.GregoryFragment (ValueList EnumerationTest)
open InvariantsUniversality.HomogeneousHost
open EastonGround
noncomputable section
namespace InvariantsUniversality.RandomCollapse10B1
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsAndUniversality.MeasureGeometry
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

theorem commit_read {p : Collapse} {i : ℕ} {r : Cantor} (h : stores p i r) (k : ℕ) :
    condition p ≤ if r k then matrix i k else (matrix i k)ᶜ := by
  split
  · rename_i e
    apply (condition_le_iff _ _).mpr
    apply (mem_regularOpenOfLower _ _ _).mpr
    exact fun q hq => ⟨q,le_rfl,r,stores_mono h hq,e⟩
  · rename_i e
    apply (condition_le_iff _ _).mpr
    apply (lower_mem_hnot (matrix i k : LowerSet Collapse) p).mpr
    intro q hq hq'
    obtain ⟨s,hs,t,ht,b⟩ := (mem_regularOpenOfLower (commits i k) _ q).mp hq' q le_rfl
    have er : r = t := Option.some.inj ((stores_mono h (hs.trans hq)).symm.trans ht)
    exact e (er.symm ▸ b)

def row (i : ℕ) (r : Cantor) : Cantor := fun k => r (Nat.pair i k)

theorem row_meas (i : ℕ) : Measurable (row i) :=
  measurable_pi_iff.mpr fun k => measurable_pi_apply (Nat.pair i k)

theorem row_computed (i : ℕ) (r : Cantor) : physicalTapeReducesTo (row i r) r := by
  let O : Set (ℕ →. ℕ) := {physicalTapeOracle r}
  have h : ActualTotalRecursiveIn O (fun k => (r k).toNat) := Nat.RecursiveIn.oracle _ rfl
  exact ActualTotalRecursiveIn.comp h
    (ActualTotalRecursiveIn.pair (ActualTotalRecursiveIn.const i) ActualTotalRecursiveIn.id)

theorem row_commit {p : Collapse} {i : ℕ} {r : Cantor} (h : stores p i r) :
    condition p ≤ ev x (row i ⁻¹' {r}) := by
  let A : ℕ → Set Cantor := fun k => {s | s (Nat.pair i k) = r k}
  have m (k : ℕ) : MeasurableSet (A k) :=
    ((measurable_pi_apply (Nat.pair i k) : Measurable (fun s : Cantor => s (Nat.pair i k))).eq_const
      (r k)).setOf
  have e : row i ⁻¹' {r} = ⋂ k, A k := by
    ext s
    rw [mem_preimage,mem_singleton_iff,mem_iInter]
    exact ⟨fun he k => congrFun he k,fun he => funext he⟩
  rw [e,ev_iInter x m]
  refine le_iInf fun k => ?_
  have c := commit_read h k
  cases b : r k with
  | true =>
    rw [show A k = bit (Nat.pair i k) by simp [A,bit,b],ev_bit]
    simpa only [x,Nat.unpair_pair,b,↓reduceIte] using c
  | false =>
    rw [show A k = (bit (Nat.pair i k))ᶜ by ext; simp [A,bit,b],ev_compl x (bit_meas _),ev_bit]
    simpa only [x,Nat.unpair_pair,b,↓reduceIte,Bool.false_eq_true] using c

theorem ground_hit (r : Cantor) : (⨆ i, ev x (row i ⁻¹' {r})) = ⊤ := by
  refine eq_top_of_all_roSet _ fun p => (roSet_iSup _ p).mpr ?_
  intro q _
  let s : Collapse := entries q ++ [r]
  have h : stores s (entries q).length r := List.getElem?_concat_length
  exact ⟨s,⟨[r],rfl⟩,_,(condition_le_iff _ _).mp (row_commit h)⟩

theorem cone_meas (r : Cantor) : MeasurableSet {s | physicalTapeReducesTo r s} := by
  rw [show {s | physicalTapeReducesTo r s} = {s | CompilesTape r s}
    from Set.ext (fun s => (compilesTape_iff_actual_recursiveIn r s).symm)]
  exact compilesTape_measurable _ _ measurable_const measurable_id

theorem ground_cone (r : Cantor) : ev x {s | physicalTapeReducesTo r s} = ⊤ := by
  apply top_unique
  rw [← ground_hit r]
  refine iSup_le fun i => ev_mono x ((measurableSet_singleton _).preimage
    (row_meas i)) (cone_meas r) ?_
  intro s h
  change row i s = r at h
  exact h ▸ row_computed i s

theorem cone_transfer {A : Set Cantor} (m : MeasurableSet A)
    (h : ∃ r : Cantor, ∀ s, physicalTapeReducesTo r s → s ∈ A) : ev x A = ⊤ := by
  obtain ⟨r,hr⟩ := h
  exact top_unique ((ground_cone r).ge.trans (ev_mono x (cone_meas r) m fun s => hr s))
end InvariantsUniversality.RandomCollapse10B1
