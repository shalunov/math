import IUGHClosedDominationA11

/-! Countable well-founded relations coding coanalytic predicates. -/
namespace IUA11.Choice
open Set MeasureTheory GH Topology

theorem closed_projection {Z : Type} [TopologicalSpace Z] [T2Space Z] {A : Set Z}
    (h : AnalyticSet A) :
    ∃ F : Set (Z × Par), IsClosed F ∧ ∀ z, z ∈ A ↔ ∃ u, (z,u) ∈ F := by
  rw [AnalyticSet] at h
  rcases h with rfl | ⟨f,hf,rfl⟩
  · exact ⟨∅, isClosed_empty, by simp⟩
  · exact ⟨{p | f p.2 = p.1},isClosed_eq (hf.comp continuous_snd) continuous_fst, fun _ => Iff.rfl⟩

abbrev Node := Σ n : ℕ, Fin n → ℕ
abbrev Reln := Node → Node → Prop

namespace Tree
variable {Z : Type} [TopologicalSpace Z]

def tape (i : Node) (n : ℕ) : ℕ := if h : n < i.1 then i.2 ⟨n,h⟩ else 0

def front (w : Par) (n : ℕ) : Node := ⟨n,fun i => w i.val⟩

theorem tape_front (w : Par) (n i : ℕ) (h : i < n) : tape (front w n) i = w i := by
  simp [tape,front,h]

def possible (F : Set (Z × Par)) (i : Node) :=
  {z : Z | ∃ w, (z,w) ∈ F ∧ ∀ n < i.1, tape i n = w n}

def rel (F : Set (Z × Par)) (z : Z) (i j : Node) :=
  j.1 < i.1 ∧ (∀ n < j.1, tape j n = tape i n) ∧ z ∈ closure (possible F i)

theorem rel_meas [MeasurableSpace Z] [BorelSpace Z] (F : Set (Z × Par)) (i j : Node) :
    MeasurableSet {z | rel F z i j} := by
  unfold rel
  simp only [ofPred_and]
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter isClosed_closure.measurableSet)

theorem wf_iff {F : Set (Z × Par)} (hf : IsClosed F) (z : Z) :
    WellFounded (rel F z) ↔ ¬ ∃ w, (z,w) ∈ F := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  · rintro hn ⟨w,hw⟩
    apply hn.false
    refine ⟨front w,fun n => ⟨Nat.lt_succ_self n, ?_,subset_closure ⟨w,hw,?_⟩⟩⟩
    · intro i hi
      exact (tape_front w n i hi).trans (tape_front w (n+1) i (Nat.lt_succ_of_lt hi)).symm
    · exact tape_front w (n+1)
  · intro hn
    rw [← not_nonempty_iff]
    rintro ⟨f,hf'⟩
    have hgt (n : ℕ) : n ≤ (f n).1 := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hf' n).1)
    let w : Par := fun i => tape (f (i+1)) i
    have stable (i n : ℕ) (hin : i < n) : w i = tape (f n) i := by
      induction n, hin using Nat.le_induction with
      | base => rfl
      | succ n h ih => exact ih.trans ((hf' n).2.1 i (lt_of_lt_of_le h (hgt n)))
    apply hn
    refine ⟨w, ?_⟩
    rw [← hf.closure_eq,mem_closure_iff_nhds]
    intro W hW
    obtain ⟨u,hu,v,hv,hsub⟩ := mem_nhds_prod_iff.mp hW
    obtain ⟨v',hv',hop,hw⟩ := mem_nhds_iff.mp hv
    obtain ⟨n,hd⟩ := PiNat.exists_disjoint_cylinder hop.isClosed_compl
      (show w ∉ v'ᶜ from not_not.mpr hw)
    obtain ⟨z',hz',w',hw',hpre⟩ := mem_closure_iff_nhds.mp (hf' n).2.2 u hu
    have hcy : w' ∈ PiNat.cylinder w n := by
      intro i hi
      exact (hpre i (lt_of_lt_of_le (Nat.lt_succ_of_lt hi) (hgt (n+1)))).symm.trans
        (stable i (n+1) (Nat.lt_succ_of_lt hi)).symm
    exact ⟨(z',w'),hsub ⟨hz',hv' (by_contra fun h => Set.disjoint_left.mp hd h hcy)⟩,hw'⟩

end Tree

theorem coanalytic_rel {Z : Type} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {A : Set Z} (h : AnalyticSet Aᶜ) :
    ∃ R : Z → Reln, (∀ i j, MeasurableSet {z | R z i j}) ∧ ∀ z, z ∈ A ↔ WellFounded (R z) := by
  obtain ⟨F,hF,hp⟩ := closed_projection h
  exact ⟨Tree.rel F,Tree.rel_meas F,fun z =>
    by rw [Tree.wf_iff hF,← hp]; simp⟩

end IUA11.Choice
