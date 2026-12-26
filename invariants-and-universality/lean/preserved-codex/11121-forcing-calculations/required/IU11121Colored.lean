import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Continuum

/-! The well-ordered assignment at geo:t:spectra, lines 1395–1397.
The support of a point and the support of a test have different indices.
First choose a fresh point for each test and color. Then assign distinct
coordinates to *all* points, including those with no request. -/

open Set Cardinal Function
namespace IU11121.Colored
universe u

theorem fresh {A B : Type u} (V : A → Set B) (h : ∀ a, #A ≤ #(V a)) :
    ∃ f : A → B, Injective f ∧ ∀ a, f a ∈ V a := by
  classical
  obtain ⟨r, hr, e⟩ := exists_ord_eq A
  let : IsWellOrder A r := hr
  have next (a : A) (v : ∀ b, r b a → B) :
      (V a \ range (fun b : {b // r b a} => v b.1 b.2)).Nonempty := by
    apply sdiff_nonempty_of_mk_lt_mk
    exact lt_of_le_of_lt mk_range_le ((card_typein_lt a e).trans_le (h a))
  let chooseAt (a : A) (v : ∀ b, r b a → B) := (next a v).choose
  let wf : WellFounded r := IsWellOrder.wf
  let f : A → B := wf.fix (C := fun _ => B) chooseAt
  have step (a : A) : f a ∈ V a ∧
      f a ∉ range (fun b : {b // r b a} => f b.1) := by
    have eq : f a = chooseAt a (fun b _ => f b) := wf.fix_eq chooseAt a
    exact eq.symm ▸ (next a (fun b _ => f b)).choose_spec
  have ne {a b : A} (hab : r a b) : f a ≠ f b :=
    fun eq => (step b).2 ⟨⟨a, hab⟩, eq⟩
  refine ⟨f, ?_, fun a => (step a).1⟩
  intro a b eq
  rcases trichotomous (r := r) a b with hlt|he|hgt
  · exact (ne hlt eq).elim
  · exact he
  · exact (ne hgt eq.symm).elim

/-- An arbitrary collection of positive-section requests, using the
actual coordinate availability and the small supports of individual points. -/
theorem assign {X D J : Type u} [Nonempty J]
    (good : D → Set X) (allowed : X → D → Set J) (avoid : X → Set J)
    (hd : #(D × J) ≤ #X) (hx : ℵ₀ < #X)
    (hgood : ∀ d, #X ≤ #(good d)) (room : #X ≤ #J)
    (hlarge : ∀ x d, x ∈ good d → #X ≤ #(allowed x d))
    (hsmall : ∀ x, (avoid x).Countable) :
    ∃ (index color : X → J), Injective index ∧ (∀ x, index x ∉ avoid x) ∧
      ∀ d j, ∃ x, x ∈ good d ∧ color x = j ∧ index x ∈ allowed x d := by
  classical
  obtain ⟨pick, inj, prop⟩ := fresh (fun z : D × J => good z.1)
    (fun z => hd.trans (hgood z.1))
  let need (x : X) : Set J :=
    if h : ∃ z, pick z = x then allowed x h.choose.1 else univ
  have spec (z : D × J) : need (pick z) = allowed (pick z) z.1 := by
    have ex : ∃ w, pick w = pick z := ⟨z,rfl⟩
    unfold need
    rw [dite_eq_left ex, inj ex.choose_spec]
  have enough (x : X) : #X ≤ #(need x) := by
    by_cases h : ∃ z, pick z = x
    · obtain ⟨z,rfl⟩ := h
      rw [spec]
      exact hlarge _ _ (prop z)
    · simpa only [need, dite_eq_right h, mk_univ] using room
  have many (x : X) : #X ≤ #(need x \ avoid x : Set J) := by
    have less := hx.trans_le (enough x)
    have small := (mk_le_aleph0_iff.mpr (hsmall x)).trans_lt less
    rw [mk_sdiff_eq_left (aleph0_le_mk_set.mp less.le) small]
    exact enough x
  obtain ⟨index, hi, hinc⟩ := fresh _ many
  let color (x : X) : J :=
    if h : ∃ z, pick z = x then h.choose.2 else Classical.arbitrary J
  refine ⟨index,color,hi,fun x => (hinc x).2,?_⟩
  intro d j
  have ex : ∃ z, pick z = pick (d,j) := ⟨(d,j),rfl⟩
  refine ⟨pick (d,j), prop (d,j), ?_, ?_⟩
  · unfold color
    rw [dite_eq_left ex, inj ex.choose_spec]
  · rw [← spec (d,j)]
    exact (hinc _).1

end IU11121.Colored
