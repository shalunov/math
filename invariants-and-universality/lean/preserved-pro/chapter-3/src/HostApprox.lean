import HostStructures

open Set Function MeasureTheory
open scoped Classical

namespace InvariantsUniversality.HomogeneousHost.Scott
variable {I : Type*} [LinearOrder I] [WellFoundedLT I]
variable {X : Type*}
noncomputable def Approx : I → Diagram → Word → Diagram → Word → Prop :=
  wellFounded_lt.fix fun i f M u N v =>
    Atomic M u N v ∧ ∀ j : Set.Iio i,
      (∀ a : ℕ, ∃ b : ℕ, f j.val j.property M (a::u) N (b::v)) ∧
      (∀ b : ℕ, ∃ a : ℕ, f j.val j.property M (a::u) N (b::v))

theorem approx_eq (i : I) (M : Diagram) (u : Word) (N : Diagram) (v : Word) :
    Approx i M u N v = (Atomic M u N v ∧ ∀ j : Set.Iio i,
      (∀ a : ℕ, ∃ b : ℕ, Approx j.val M (a::u) N (b::v)) ∧
      (∀ b : ℕ, ∃ a : ℕ, Approx j.val M (a::u) N (b::v))) := by
  unfold Approx
  rw [WellFounded.fix_eq]

def leLayer (M : X → Diagram) (i : I) (x y : X) :=
  ∀ u, ∃ v, Approx i (M x) u (M y) v

theorem approx_symm {i : I} {M N : Diagram} {u v : Word}
    (h : Approx i M u N v) : Approx i N v M u := by
  induction i using WellFoundedLT.induction generalizing u v with
  | ind i ih =>
    rw [approx_eq] at h ⊢
    refine ⟨fun z => (h.1 z).symm, fun j => ⟨?_, ?_⟩⟩
    · intro b
      obtain ⟨a, ha⟩ := (h.2 j).2 b
      exact ⟨a, ih _ j.property ha⟩
    · intro a
      obtain ⟨b, hb⟩ := (h.2 j).1 a
      exact ⟨b, ih _ j.property hb⟩

theorem approx_trans {i : I} {M N P : Diagram} {u v w : Word}
    (h : Approx i M u N v) (k : Approx i N v P w) : Approx i M u P w := by
  induction i using WellFoundedLT.induction generalizing u v w with
  | ind i ih =>
    rw [approx_eq] at h k ⊢
    refine ⟨fun z => (h.1 z).trans (k.1 z), fun j => ⟨?_, ?_⟩⟩
    · intro a
      obtain ⟨b, hb⟩ := (h.2 j).1 a
      obtain ⟨c, hc⟩ := (k.2 j).1 b
      exact ⟨c, ih _ j.property hb hc⟩
    · intro c
      obtain ⟨b, hb⟩ := (k.2 j).2 c
      obtain ⟨a, ha⟩ := (h.2 j).2 b
      exact ⟨a, ih _ j.property ha hb⟩

theorem approx_iso (i : I) {M N : Diagram} (e : ℕ ≃ ℕ) (h : ∀ t, M t = N (t.map e))
    (u : Word) : Approx i M u N (u.map e) := by
  induction i using WellFoundedLT.induction generalizing u with
  | ind i ih =>
    rw [approx_eq]
    refine ⟨atomic_iso e h u, fun j => ⟨fun a => ⟨e a, ih _ j.property (a::u)⟩, ?_⟩⟩
    intro b
    exact ⟨e.symm b, by simpa using ih _ j.property (e.symm b :: u)⟩

theorem layer_trans (M : X → Diagram) (i : I) (x y z : X)
    (h : leLayer M i x y) (k : leLayer M i y z) : leLayer M i x z := by
  intro u
  obtain ⟨v, hv⟩ := h u
  obtain ⟨w, hw⟩ := k v
  exact ⟨w, approx_trans hv hw⟩

variable [MeasurableSpace X] [Countable I]

theorem approx_borel (i : I) {M N : X → Diagram} (m : Measurable M) (n : Measurable N)
    (u v : Word) : MeasurableSet {x | Approx i (M x) u (N x) v} := by
  induction i using WellFoundedLT.induction generalizing u v with
  | ind i ih =>
    simp only [approx_eq (i := i)]
    apply MeasurableSet.inter (atomic_borel m n u v)
    apply allB
    intro j
    exact MeasurableSet.inter
      (allB fun a => exB fun b => ih _ j.property (a::u) (b::v))
      (allB fun b => exB fun a => ih _ j.property (a::u) (b::v))

theorem layer_borel {M : X → Diagram} (m : Measurable M) (i : I) :
    MeasurableSet {p : X × X | leLayer M i p.1 p.2} :=
  allB fun u => exB fun v => approx_borel i (m.comp measurable_fst) (m.comp measurable_snd) u v

end InvariantsUniversality.HomogeneousHost.Scott
