import IU13BValid
import IU13BGeneric

namespace IU13B
open Set

/-- No canonical enumeration is needed. Every code for a triple gives the
same answer, on every stream. -/
theorem R.Codes.reads {p : R} {c : Code} (hc : p.Codes c) (r : Stream) :
    Reads c r ↔ p.Test r := by
  unfold Reads
  rw [hc.1]
  constructor
  · rintro ⟨a,b,d⟩
    refine ⟨fun n hn => (hc.2.1 n hn).symm.trans (a n hn), ?_, ?_⟩
    · intro x y h
      obtain ⟨i,k,e⟩ := (hc.2.2.1 x y).mp h
      have t := b i k
      rw [e] at t
      exact t
    · intro x hx
      obtain ⟨i,k,rfl⟩ := (hc.2.2.2 x).mp hx
      exact d i k
  · rintro ⟨a,b,d⟩
    exact ⟨fun n hn => (hc.2.1 n hn).trans (a n hn),
      fun i k => b _ _ ((hc.2.2.1 _ _).mpr ⟨i,k,rfl⟩),
      fun i k => d _ ((hc.2.2.2 _).mpr ⟨i,k,rfl⟩)⟩

namespace Stock.Meets
variable {S : Stock} {G : Set R} (f : S.Meets G)
include f

theorem real_member_iff {p : R} (hp : p ∈ S.pool) {x : C}
    (hx : p.Codes (codeEquiv.symm x)) :
    p ∈ G ↔ Reads (codeEquiv.symm x) (streamEquiv.symm (streamEquiv f.stream)) := by
  rw [streamEquiv.symm_apply_apply, hx.reads, f.member_iff hp]

theorem cantor_trace (A : Set (C × C))
    (ht : ∀ u : C → C, Continuous u → MeasurableSet {x | (x, u x) ∈ A}) :
    ∃ T : Set C, MeasurableSet T ∧ ∀ x, S.Old x → (x ∈ T ↔ (x,g f.stream x) ∈ A) := by
  refine ⟨⋃ j, K f.stream j ∩ {x | (x,h f.stream j x) ∈ A},
    MeasurableSet.iUnion fun j => (K_closed _ j).measurableSet.inter
      (ht _ (h_continuous _ j)), ?_⟩
  intro x hx
  rw [mem_iUnion]
  constructor
  · rintro ⟨j,hxj,hA⟩
    rw [← h_eq_g hxj]
    exact hA
  · intro hA
    obtain ⟨j,hxj,e⟩ := f.cover hx
    rw [← e] at hA
    exact ⟨j,hxj,hA⟩

theorem line_trace (A : Set (ℝ × ℝ))
    (ht : ∀ u : ℝ → ℝ, Continuous u → MeasurableSet {x | (x, u x) ∈ A}) (n : ℕ) :
    ∃ T : Set C, MeasurableSet T ∧
      ∀ x, S.Old x → (x ∈ T ↔ (x,g f.stream x) ∈ Line.realPull A n) :=
  Line.realPull_oldTrace A ht n {x | S.Old x} (K f.stream) (g f.stream)
    (K_closed _) (g_continuousOn _) f.fixed (fun _ hx => by
      obtain ⟨j,k,_⟩ := f.cover hx
      exact ⟨j,k⟩)
