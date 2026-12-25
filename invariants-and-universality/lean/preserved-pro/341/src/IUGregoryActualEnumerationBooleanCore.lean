import IUGregoryActualBooleanReadCore
import IUGregoryBorelForceCompiler

universe u

namespace InvariantsUniversality.HomogeneousHost
open Set Function
open InvariantsUniversality.GregoryFragment
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- Interpretation of the existing countable Borel code in an arbitrary
complete Boolean algebra. It leaves the original enumeration syntax
(and its specialized Gregory forcing compiler) unchanged. -/
def enumerationBooleanValue (V : ℕ→ℕ→B) : EnumerationTest→B
  | .atom i k b => if b then V i k else (V i k)ᶜ
  | .neg c => (enumerationBooleanValue V c)ᶜ
  | .conjunction cs => ⨅ j,enumerationBooleanValue V (cs j)

def booleanReadEnumeration (R : BooleanRead B) (V : ℕ→ℕ→B) : ValueList :=
  fun i k=>decide (V i k∈R.yes)

def enumerationBooleanCovers (V : ℕ→ℕ→B) : EnumerationTest→Set (Set B)
  | .atom i k _=>{{V i k,(V i k)ᶜ}}
  | .neg c => insert {enumerationBooleanValue V c,(enumerationBooleanValue V c)ᶜ}
      (enumerationBooleanCovers V c)
  | .conjunction cs =>
      insert (insert (⨅ j,enumerationBooleanValue V (cs j))
        (range (fun j=>(enumerationBooleanValue V (cs j))ᶜ)))
        (⋃ j,enumerationBooleanCovers V (cs j))

theorem enumerationBooleanCovers_countable (V : ℕ→ℕ→B) (c : EnumerationTest) :
    (enumerationBooleanCovers V c).Countable := by
  induction c with
  | atom => exact countable_singleton _
  | neg c ih => exact ih.insert _
  | conjunction cs ih => exact (countable_iUnion ih).insert _

theorem enumerationBooleanCovers_top (V : ℕ→ℕ→B) (c : EnumerationTest)
    {S : Set B} (h : S∈enumerationBooleanCovers V c) : sSup S=⊤ := by
  induction c with
  | atom i k b =>
    change S∈({{V i k,(V i k)ᶜ}} : Set (Set B)) at h
    rw [mem_singleton_iff.mp h,sSup_insert,sSup_singleton,sup_compl_eq_top]
  | neg c ih =>
    change S∈insert _ (enumerationBooleanCovers V c) at h
    rcases mem_insert_iff.mp h with rfl|ht
    · rw [sSup_insert,sSup_singleton,sup_compl_eq_top]
    · exact ih ht
  | conjunction cs ih =>
    change S∈insert _ (⋃ j,enumerationBooleanCovers V (cs j)) at h
    rcases mem_insert_iff.mp h with rfl|ht
    · rw [sSup_insert,sSup_range,←compl_iInf,sup_compl_eq_top]
    · obtain ⟨i,hi⟩:=mem_iUnion.mp ht
      exact ih i hi

theorem enumerationBoolean_read (V : ℕ→ℕ→B) (c : EnumerationTest) (R : BooleanRead B)
    (hit : R.respects (enumerationBooleanCovers V c)) :
    enumerationBooleanValue V c∈R.yes ↔ c.eval (booleanReadEnumeration R V) := by
  induction c with
  | atom i k b =>
    change (if b then V i k else (V i k)ᶜ)∈R.yes↔decide (V i k∈R.yes)=b
    cases b
    · simp only [Bool.false_eq_true,ite_false,decide_eq_false_iff_not]
      exact R.decision_of_partition (hit _ (mem_singleton _))
    · simp only [ite_true,decide_eq_true_eq]
  | neg c ih =>
    change (enumerationBooleanValue V c)ᶜ∈R.yes↔¬c.eval _
    have child : R.respects (enumerationBooleanCovers V c) :=
      fun S hS=>hit S (mem_insert_of_mem _ hS)
    rw [R.decision_of_partition (hit _ (mem_insert _ _)),ih child]
  | conjunction cs ih =>
    let f (j : ℕ) := enumerationBooleanValue V (cs j)
    change (⨅ j,f j)∈R.yes↔∀ j,(cs j).eval _
    have read (j : ℕ) : f j∈R.yes↔(cs j).eval (booleanReadEnumeration R V) :=
      ih j (fun S hS=>hit S (mem_insert_of_mem _ (mem_iUnion.mpr ⟨j,hS⟩)))
    constructor
    · intro h j
      exact (read j).mp (R.up h (iInf_le _ j))
    · intro h
      obtain ⟨q,hq,hqr⟩:=hit _ (mem_insert _ _)
      change q∈insert (⨅ j,f j) (range (fun j=>(f j)ᶜ)) at hq
      rcases mem_insert_iff.mp hq with rfl|⟨j,rfl⟩
      · exact hqr
      · exact (R.not_compl ((read j).mpr (h j)) hqr).elim

theorem exists_booleanRead_respecting {C : Set (Set B)} (hc : C.Countable)
    (top : ∀ S∈C,sSup S=⊤) {b : B} (hb : b≠⊥) :
    ∃ R : BooleanRead B,b∈R.yes ∧ R.respects C := by
  have nt : Nontrivial B := nontrivial_of_ne b ⊥ hb
  let J := ↥(insert ({⊤} : Set B) C)
  let _ : Nonempty J := ⟨⟨{⊤},mem_insert _ _⟩⟩
  let _ : Countable J := (hc.insert _).to_subtype
  obtain ⟨e,he⟩:=exists_surjective_nat J
  let U (n : ℕ) := (e n).val
  have hU n : sSup (U n)=⊤ := by
    rcases mem_insert_iff.mp (e n).2 with h|h
    · change sSup (e n).val=⊤
      rw [h,sSup_singleton]
    · exact top _ h
  obtain ⟨R,hbR,hR⟩:=exists_booleanRead_meeting U hU b hb
  refine ⟨R,hbR,fun S hS=>?_⟩
  obtain ⟨n,hn⟩:=he ⟨S,mem_insert_of_mem _ hS⟩
  have eq : U n=S := congrArg Subtype.val hn
  exact eq ▸ hR n

theorem enumerationBoolean_ext (V : ℕ→ℕ→B) (c d : EnumerationTest)
    (same : ∀ x : ValueList,c.eval x↔d.eval x) :
    enumerationBooleanValue V c=enumerationBooleanValue V d := by
  suffices step : ∀ (c d : EnumerationTest), (∀ x : ValueList,c.eval x→d.eval x) →
      enumerationBooleanValue V c≤enumerationBooleanValue V d by
    exact (step c d (fun x=>(same x).mp)).antisymm (step d c (fun x=>(same x).mpr))
  intro p q imp
  by_contra hn
  let b := enumerationBooleanValue V p⊓(enumerationBooleanValue V q)ᶜ
  have hb : b≠⊥ := by
    intro e
    exact hn (by simpa only [compl_compl] using
      (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr e) :
        enumerationBooleanValue V p≤((enumerationBooleanValue V q)ᶜ)ᶜ))
  obtain ⟨R,rB,rh⟩:=exists_booleanRead_respecting
    ((enumerationBooleanCovers_countable V p).union (enumerationBooleanCovers_countable V q))
    (by rintro S (hp|hq); exact enumerationBooleanCovers_top V p hp; exact enumerationBooleanCovers_top V q hq)
    hb
  have A := enumerationBoolean_read V p R (fun S h=>rh S (Or.inl h))
  have C := enumerationBoolean_read V q R (fun S h=>rh S (Or.inr h))
  have y := C.mpr (imp _ (A.mp (R.up rB inf_le_left)))
  exact R.not_compl y (R.up rB inf_le_right)

end
end InvariantsUniversality.HomogeneousHost
