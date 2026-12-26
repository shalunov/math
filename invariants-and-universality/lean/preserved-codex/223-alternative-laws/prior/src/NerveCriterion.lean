import NerveTrim
import NerveDiffuse

/-! The actual finite readout, with both directions under the same
support interpretation. No assumptions on common lowers or on pairs. -/

open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
noncomputable section
namespace IU223
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {M : U} {Z : TransitiveZF M} {α : Type*} {I J : Type} {A : Box Z α}
open scoped Classical

variable {L : ListIndex Z I} {K : ListIndex Z J}

def slots (L : ListIndex Z I) (s : Finset I) := s.image L.slot

def Hit (S : J → Finset I) (u : Finset J) := ∃ i, ∀ j ∈ u, i ∈ S j

variable (a : Base L) (F : Family L K) (S : J → Finset I)

structure Supports : Prop where
  internal : D (K.box.prod L.box) (fun p => p.2 ∈ S p.1)
  factors : ∀ j, Factors (observe a F j) (slots L (S j))
  computes : ∀ j, Full (fun x => ∀ i, i ∈ S j ↔ lower (sample a x i) (out a F j x))

def constantLower (j : J) (d : U) := Positive (fun x => degreeLE M d (out a F j x))

def Witness (u : Finset J) (x : R M) :=
  ∃ d ∈ M, IsDeg M d ∧ (∀ j ∈ u, degreeLE M d (out a F j x)) ∧
    ¬ ∀ j ∈ u, constantLower a F j d

def retained (L : ListIndex Z I) (s : Finset ℕ) (u : Finset J) :=
  s.filter (fun n => ∀ k ∈ u, n ∈ slots L (S k))

theorem retained_insert (s : Finset ℕ) (u : Finset J) (k : J) :
    retained S L s (insert k u) = retained S L s u ∩ slots L (S k) := by
  ext n
  simp [retained]
  tauto

theorem retained_empty (u : Finset J) (hu : u.Nonempty) (h : ¬ Hit S u)
    (s : Finset ℕ) : retained S L s u = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  have H := (Finset.mem_filter.mp hn).2
  obtain ⟨j,hj⟩ := hu
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (H j hj)
  apply h
  refine ⟨i,fun k hk => ?_⟩
  obtain ⟨l,hl,he⟩ := Finset.mem_image.mp (H k hk)
  exact L.embed he ▸ hl

variable {a F S} (Q : FairRules Z) (sup : Supports a F S)
include Q sup

theorem common_local (j : J) (u : Finset J) :
    Full fun x => ∀ d : R M, lower d (out a F j x) →
      (∀ k ∈ u, lower d (out a F k x)) →
      Local (observe a F j) (retained S L (slots L (S j)) u) x d := by
  induction u using Finset.induction_on with
  | empty =>
    have e : retained S L (slots L (S j)) ∅ = slots L (S j) := by simp [retained]
    rw [e]
    exact (start_local _ Q (sup.factors j)).mono fun _ h d hd _ => h d hd
  | @insert k u _ ih =>
    rw [retained_insert]
    have H := trim (observe a F j) (observe a F k) Q
      (retained S L (slots L (S j)) u) _ (sup.factors k)
    exact (ih.both Z H).mono fun _ h d hd allk =>
      h.2 d (allk k (Finset.mem_insert_self _ _))
        (h.1 d hd (fun l hl => allk l (Finset.mem_insert_of_mem hl)))

theorem common_constant (u : Finset J) (hu : u.Nonempty) (h : ¬ Hit S u) :
    Full fun x => ∀ d : U, IsDeg M d → (∀ j ∈ u, degreeLE M d (out a F j x)) →
      ∀ j ∈ u, constantLower a F j d := by
  have H := full_finite Z u (f:=fun j x => ∀ d : R M, lower d (out a F j x) →
    (∀ k ∈ u, lower d (out a F k x)) →
    Local (observe a F j) (retained S L (slots L (S j)) u) x d)
    (fun j _ => common_local Q sup j u)
  apply H.mono
  rintro x hx _ ⟨r,rfl⟩ hall j hj
  simp only [degreeLE_deg] at hall
  have k := hx j hj r (hall j hj) hall
  rw [retained_empty S u hu h] at k
  have em (z : R M) : mix Z ∅ x z = z := by
    apply Subtype.ext
    funext i
    simp [mix,splice]
  unfold constantLower
  simp only [degreeLE_deg]
  unfold Local at k
  simp only [em] at k
  exact k

theorem shared_input (u : Finset J) (hu : u.Nonempty) (h : Hit S u) :
    Full (Witness a F u) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := hu
  have e := full_finite Z u (f:=fun k x => ∀ l, l ∈ S k ↔ lower (sample a x l) (out a F k x))
    (fun k _ => sup.computes k)
  apply (e.both Z (shared_not_constant a F Q i j)).mono
  intro x hx
  refine ⟨draw a x i,(degrees Z).mem (sample a x i),⟨sample a x i,rfl⟩,?_,?_⟩
  · exact fun k hk => (degreeLE_deg _ _).mpr ((hx.1 k hk i).mp (hi k hk))
  · intro c
    have s := c j hj
    unfold constantLower draw at s
    simp only [degreeLE_deg] at s
    exact hx.2 s

theorem finite_criterion (u : Finset J) (hu : u.Nonempty) :
    Full (fun x => Hit S u ↔ Witness a F u x) := by
  by_cases h : Hit S u
  · exact (shared_input Q sup u hu h).mono fun _ t => iff_of_true h t
  apply (common_constant Q sup u hu h).mono
  rintro x hx
  refine iff_of_false h ?_
  rintro ⟨d,_,hd,t,r⟩
  exact r (hx d hd t)

end IU223
