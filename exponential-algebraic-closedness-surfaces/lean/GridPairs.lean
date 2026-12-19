module
public import Periods
@[expose] public section
noncomputable section
open Set Submodule
namespace EAC.ResultI.Count

theorem Small.map {α β : Type} {P : ℝ → α → Prop} {r : ℕ} (h : Small r P)
    (f : α → β) : ImageSmall r P f := by
  classical
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun t ht s hs => ?_⟩
  choose g hg hfg using fun i : ↥s => hs i.val i.property
  have inj : Function.Injective g := fun i j he => Subtype.ext
    ((hfg i).symm.trans ((congrArg f he).trans (hfg j)))
  have hh := h t ht (Finset.univ.image g) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hg i)
  simpa only [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe] using hh

variable {n : ℕ} {K : Type} [Field K] [Algebra ℂ K] {V : Set (Point n)}
  {q : (Point n → ℂ) →ₐ[ℂ] K} {a b : Row n}

def form (q : (Point n → ℂ) →ₐ[ℂ] K) (a : Row n) (z : ℂ) : Aff q :=
  (∑ j, (a j : ℂ) • coord q j) - z • (1 : Aff q)

theorem at_form {x e} (he : At q x e) (a : Row n) (z : ℂ) :
    e (form q a z) = lin a x - z := by
  simp [form,lin,map_sum,map_smul,he _]

theorem nonconstant (hq : Generic V q) (hf : Free V) (ha : a ≠ 0) (z : ℂ) :
    form q a z ≠ 0 := by
  obtain ⟨p,hp,hn⟩ := (hf a ha z).1
  obtain ⟨e,he⟩ := at_point hq hp
  intro h
  have hz := at_form he a z
  rw [h,map_zero] at hz
  exact hn (sub_eq_zero.mp hz.symm)

theorem finite_lifts (hq : Generic V q) (hc : AddDim V 1) (hf : Free V) (ha : a ≠ 0) :
    ∃ C : ℕ, ∀ z : ℂ, ∀ s : Finset (Vec n),
      (∀ x ∈ s, (∃ p ∈ V, p.1 = x) ∧ lin a x = z) → s.card ≤ C := by
  let v : Option (Fin n) → Aff q := fun j => j.elim 1 (coord q)
  obtain ⟨C,h⟩ := affine_zeros hq hc v
  refine ⟨C,fun z s hs => h (form q a z) ?_ (nonconstant hq hf ha z) s ?_⟩
  · exact Submodule.sub_mem _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (subset_span (show coord q j ∈ range v from ⟨some j,rfl⟩)))
      (Submodule.smul_mem _ _ (subset_span (show (1 : Aff q) ∈ range v from ⟨none,rfl⟩)))
  · intro x hx
    obtain ⟨⟨p,hp,rfl⟩,he⟩ := hs x hx
    obtain ⟨e,he'⟩ := at_point hq hp
    exact ⟨e,he',by rw [at_form he',he,sub_self]⟩

def dots (V : Set (Point n)) (a b : Row n) (u v : ℂ) (t : ℝ) (z : ℤ × ℤ) :=
  |(z.1 : ℝ)| ≤ height (2*t^12) ∧ |(z.2 : ℝ)| ≤ height (2*t^12) ∧
  ∃ p ∈ V, lin a p.1 = u + z.1 * turn ∧ lin b p.1 = v + z.2 * turn

/-- The required exponent for the projected integral pairs is only 2/3.
There is no exponential graph condition here. -/
def Lattice (V : Set (Point n)) (a b : Row n) :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ u v : ℂ, ∀ s : Finset (ℤ × ℤ),
    (∀ z ∈ s, dots V a b u v t z) → (s.card : ℝ) ≤ C*t^8

theorem left_ne (h : Minor a b) : a ≠ 0 := by
  obtain ⟨i,j,hh⟩ := h
  intro he
  simp [he] at hh

theorem Lattice.pull (h : Lattice V a b) (hq : Generic V q) (hc : AddDim V 1) (hf : Free V)
    (ha : Minor a b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ u v : ℂ, ∀ s : Finset (Vec n),
      (∀ x ∈ s, (∃ p ∈ V, p.1 = x) ∧ ‖lin a x‖ ≤ 2*t^12 ∧ ‖lin b x‖ ≤ 2*t^12 ∧
        Complex.exp (lin a x) = u ∧ Complex.exp (lin b x) = v) → (s.card : ℝ) ≤ C*t^8 := by
  classical
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨N,hN⟩ := finite_lifts hq hc hf (left_ne ha)
  refine ⟨C*(N+1),one_le_mul_of_one_le_of_one_le hC (by simp),fun t ht u v s hs => ?_⟩
  let f := fun x => (winding (lin a x),winding (lin b x))
  have hz (x) (hx : x ∈ s) : lin a x = Complex.log u + (f x).1 * turn := by
    rw [← (hs x hx).2.2.2.1]
    exact log_period _
  have him := h t ht (Complex.log u) (Complex.log v) (s.image f) (by
    intro z h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨⟨p,hp,rfl⟩,hl,hr,_,hv⟩ := hs x hx
    exact ⟨winding_le hl,winding_le hr,p,hp,hz _ hx,by rw [← hv]; exact log_period _⟩)
  have hm : MapsTo f (↑s) (↑(s.image f)) := fun x hx => Finset.mem_image_of_mem _ hx
  rw [Finset.card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ s.image f, ((N:ℝ)+1) := by
      apply Finset.sum_le_sum
      intro z _
      have h' := hN (Complex.log u + z.1 * turn) (s.filter (f · = z)) (by
        intro x hx
        obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
        exact ⟨(hs x h₁).1,by rw [hz x h₁,h₂]⟩)
      exact (Nat.cast_le.mpr h').trans (by linarith)
    _ = ((s.image f).card : ℝ) * (N+1) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (C*t^8)*(N+1) := mul_le_mul_of_nonneg_right him (by positivity)
    _ = _ := by ring

end EAC.ResultI.Count
end
