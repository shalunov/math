module
public import Goals
public import Mathlib.Order.Zorn
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.StrictInitial

variable {n : ℕ} {V : Set (Point n)} {X : Set (Vec n)}

/-- The affine Zariski closure for the `Poly` presentation in `Goals`. -/
def hull (A : Set (Vec n)) : Set (Vec n) :=
  {z | ∀ f, Poly f → (∀ x ∈ A, f x = 0) → f z = 0}

theorem subset_hull (A : Set (Vec n)) : A ⊆ hull A :=
  fun _ hx _ _ hf => hf _ hx

theorem hull_closed (A : Set (Vec n)) : hull (hull A) ⊆ hull A := by
  intro z hz f hf he
  exact hz f hf (fun y hy => hy f hf he)

theorem hull_le_infinity {A : Set (Vec n)} (ha : A ⊆ infinity V) :
    hull A ⊆ infinity V := by
  intro z hz f hf he
  have hp : Poly (fun x : Vec n => f (deform 0 x)) := by
    apply hf.comp
    intro i
    cases i with
    | none => exact Poly.c _
    | some j => exact Poly.x j
  exact hz _ hp (fun x hx => ha hx f hf he)

def saturation (A : Set (Vec n)) : Set (Vec n) :=
  {y | ∃ x ∈ A, ∃ t : ℂ, t ≠ 0 ∧ y = t • x}

theorem subset_saturation (A : Set (Vec n)) : A ⊆ saturation A :=
  fun x hx => ⟨x,hx,1,one_ne_zero,(one_smul ℂ x).symm⟩

theorem hull_prime {A : Set (Vec n)} (ha : A.Nonempty)
    (hp : ∀ f g, Poly f → Poly g → (∀ x ∈ A, f x * g x = 0) →
      (∀ x ∈ A, f x = 0) ∨ ∀ x ∈ A, g x = 0) : ClosedPrime (hull A) := by
  refine ⟨ha.mono (subset_hull A),hull_closed A,?_⟩
  intro f g hf hg hfg
  rcases hp f g hf hg (fun x hx => hfg x (subset_hull A hx)) with h|h
  · exact Or.inl (fun x hx => hx _ hf h)
  · exact Or.inr (fun x hx => hx _ hg h)

theorem saturation_prime (hX : ClosedPrime X) : ClosedPrime (hull (saturation X)) := by
  apply hull_prime (hX.1.mono (subset_saturation X))
  intro f g hf hg hfg
  have ray {F : Vec n → ℂ} (hF : Poly F) (x : Vec n) : UP (fun t : ℂ => F (t • x)) :=
    hF.path (fun t => t • x) (fun i => UP.x.mul (UP.c (x i)))
  have fixed {F : Vec n → ℂ} (hF : Poly F) (t : ℂ) : Poly (fun x : Vec n => F (t • x)) :=
    hF.comp (fun x => t • x) (fun i => (Poly.c t).mul (Poly.x i))
  have sep (t : ℂ) (ht : t ≠ 0) :=
    hX.2.2 _ _ (fixed hf t) (fixed hg t)
      (fun x hx => hfg _ (show t • x ∈ saturation X from ⟨x,hx,t,ht,rfl⟩))
  by_cases hz : ∀ y ∈ saturation X, f y = 0
  · exact Or.inl hz
  right
  push Not at hz
  obtain ⟨_,⟨x,hx,t,_,rfl⟩,hn⟩ := hz
  rintro _ ⟨y,hy,u,_,rfl⟩
  have d : ∀ s : ℂ, f (s • x) * g (s • y) = 0 := by
    apply ((ray hf x).mul (ray hg y)).cofinite (Set.finite_singleton (0 : ℂ))
    intro s hs
    rcases sep s (by simpa using hs) with h|h
    · exact mul_eq_zero.mpr (Or.inl (h x hx))
    · exact mul_eq_zero.mpr (Or.inr (h y hy))
  exact (((ray hf x).product_zero (ray hg y) d).resolve_left (fun h => hn (h t))) u

/-- A maximal irreducible component of the ordinary special fibre is itself
a cone. The proof does not assume (or need) finiteness of components. -/
theorem maximal_cone (hsub : X ⊆ infinity V) (hX : ClosedPrime X)
    (hmax : ∀ Y, X ⊆ Y → Y ⊆ infinity V → ClosedPrime Y → Y = X) :
    ∀ x ∈ X, ∀ t : ℂ, t ≠ 0 → t • x ∈ X := by
  have hs : saturation X ⊆ infinity V := by
    rintro _ ⟨x,hx,t,ht,rfl⟩
    exact infinity_cone (hsub hx) t ht
  have eq := hmax _ ((subset_saturation X).trans (subset_hull _))
    (hull_le_infinity hs) (saturation_prime hX)
  intro x hx t ht
  rw [← eq]
  exact subset_hull _ (show t • x ∈ saturation X from ⟨x,hx,t,ht,rfl⟩)

/-- A maximal component containing an arbitrary closed irreducible seed. -/
theorem extend_component (hX : ClosedPrime X) (hsub : X ⊆ infinity V) :
    ∃ M : Set (Vec n), X ⊆ M ∧ M ⊆ infinity V ∧ ClosedPrime M ∧
      ∀ Y, M ⊆ Y → Y ⊆ infinity V → ClosedPrime Y → Y = M := by
  classical
  let S : Set (Set (Vec n)) := {Y | Y ⊆ infinity V ∧ ClosedPrime Y}
  obtain ⟨M,hXM,hm⟩ := zorn_subset_nonempty S (x := X) (hx := ⟨hsub,hX⟩) (by
    intro c hs chain cn
    let A := ⋃₀ c
    have inA {Y} (hY : Y ∈ c) : Y ⊆ A := subset_sUnion_of_mem hY
    have inV : A ⊆ infinity V := by
      rintro x ⟨Y,hY,hx⟩
      exact (hs hY).1 hx
    obtain ⟨Y,hY⟩ := cn
    have hn : A.Nonempty := ((hs hY).2.1).mono (inA hY)
    refine ⟨hull A,⟨hull_le_infinity inV,hull_prime hn ?_⟩,fun U hU => (inA hU).trans (subset_hull _)⟩
    intro f g hf hg hfg
    by_cases hz : ∀ x ∈ A, f x = 0
    · exact Or.inl hz
    right
    push Not at hz
    obtain ⟨x,⟨U,hU,hx⟩,hx0⟩ := hz
    rintro y ⟨T,hT,hy⟩
    have step (Z : Set (Vec n)) (hZ : Z ∈ c) (hxZ : x ∈ Z) (hyZ : y ∈ Z) : g y = 0 :=
      (((hs hZ).2.2.2 f g hf hg (fun w hw => hfg w (inA hZ hw))).resolve_left
        (fun h => hx0 (h x hxZ))) y hyZ
    rcases chain.total hU hT with h|h
    · exact step T hT (h hx) hy
    · exact step U hU hx (h hy))
  exact ⟨M,hXM,hm.prop.1,hm.prop.2,fun _ hMY hY hp =>
    (hm.eq_of_subset (show _ ∈ S from ⟨hY,hp⟩) hMY).symm⟩

theorem lower_mono {A B : Set (Vec n)} {d : ℕ} (h : A ⊆ B) :
    AtLeast A id d → AtLeast B id d := by
  rintro ⟨s,hs⟩
  exact ⟨s,fun f hf hz => hs f hf (fun x hx => hz x (h hx))⟩

/-- The literal ordinary selector input, from an independent two-coordinate
seed and the upper bound on the special fibre. Maximality and all nonzero
complex scalings are now consequences, not extra input. -/
theorem initial_of_seed (hsub : X ⊆ infinity V) (hX : ClosedPrime X)
    (lo : AtLeast X id 2) (hi : ¬AtLeast (infinity V) id 3) :
    ∃ M, InitialComponent V M := by
  obtain ⟨M,hXM,hMV,hM,hm⟩ := extend_component hX hsub
  exact ⟨M,hMV,hM,hm,lower_mono hXM lo,fun h => hi (lower_mono hMV h),
    maximal_cone hMV hM hm⟩


/-- If a union projects dominantly to affine space, one of the two pieces
already does. A product of two nonzero projection equations stays nonzero. -/
theorem dominant_union {A B : Set (Vec n)} {d : ℕ} (p : Vec n → Vec d)
    (h : Dominant (A ∪ B) p) : Dominant A p ∨ Dominant B p := by
  classical
  by_contra! hn
  obtain ⟨ha,hb⟩ := hn
  unfold Dominant at ha hb
  push Not at ha hb
  obtain ⟨f,hf,hfA,u,hu⟩ := ha
  obtain ⟨g,hg,hgB,v,hv⟩ := hb
  have hz := h _ (hf.mul hg) (by
    rintro x (hx|hx)
    · exact mul_eq_zero.mpr (Or.inl (hfA x hx))
    · exact mul_eq_zero.mpr (Or.inr (hgB x hx)))
  obtain ⟨F,hF⟩ := as_polynomial hf
  obtain ⟨G,hG⟩ := as_polynomial hg
  have he : F * G = 0 := MvPolynomial.funext fun y => by
    simpa only [map_mul,map_zero,← hF,← hG] using hz y
  rcases mul_eq_zero.mp he with h'|h'
  · exact hu (by rw [hF,h',map_zero])
  · exact hv (by rw [hG,h',map_zero])

private def equations (A : Set (Vec n)) : Ideal (MvPolynomial (Fin n) ℂ) where
  carrier := {p | ∀ x ∈ A, MvPolynomial.eval x p = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x hx
    simp only [map_add,hf x hx,hg x hx,add_zero]
  smul_mem' := by
    intro f g hg x hx
    simp only [smul_eq_mul,map_mul,hg x hx,mul_zero]

private theorem equations_anti {A B : Set (Vec n)} (h : A ⊆ B) :
    equations B ≤ equations A :=
  fun _ hf x hx => hf x (h hx)

/-- Noetherian reduction for a fixed dominant coordinate projection. We take
a maximal vanishing ideal among subsets retaining this very projection,
not a maximal ideal of the polynomial ring. -/
theorem prime_seed {d : ℕ} (h : AtLeast (infinity V) id d) :
    ∃ X, X ⊆ infinity V ∧ ClosedPrime X ∧ AtLeast X id d := by
  classical
  obtain ⟨s,hs⟩ := h
  let p : Vec n → Vec d := fun x i => x (s i)
  let P (A : Set (Vec n)) : Prop := A ⊆ infinity V ∧ Dominant A p
  obtain ⟨A,hmax⟩ := exists_maximalFor_of_wellFoundedGT P equations
    (show ∃ A, P A from ⟨infinity V,Subset.rfl,hs⟩)
  obtain ⟨hi,hd⟩ : A ⊆ infinity V ∧ Dominant A p := hmax.1
  have hn : A.Nonempty := by
    by_contra! he
    have h0 := hd _ (Poly.c 1) (fun x hx => False.elim (by simpa [he] using hx)) 0
    exact one_ne_zero h0
  have pull (B : Set (Vec n)) (hBA : B ⊆ A) (hB : Dominant B p)
      (f : Vec n → ℂ) (hf : Poly f) (hz : ∀ x ∈ B, f x = 0) :
      ∀ x ∈ A, f x = 0 := by
    obtain ⟨F,hF⟩ := as_polynomial hf
    have hF' : F ∈ equations B := fun x hx => (hF x).symm.trans (hz x hx)
    have reverse : equations B ≤ equations A :=
      hmax.2 (show P B from ⟨hBA.trans hi,hB⟩) (equations_anti hBA)
    intro x hx
    exact (hF x).trans ((reverse hF') x hx)
  refine ⟨hull A,hull_le_infinity hi,hull_prime hn ?_,s,?_⟩
  · intro f g hf hg hfg
    let B := {x ∈ A | f x = 0}
    let C := {x ∈ A | g x = 0}
    have e : A = B ∪ C := by
      ext x
      constructor
      · intro hx
        rcases mul_eq_zero.mp (hfg x hx) with e|e
        · exact Or.inl ⟨hx,e⟩
        · exact Or.inr ⟨hx,e⟩
      · rintro (hx|hx) <;> exact hx.1
    rcases dominant_union p (e ▸ hd) with hB|hC
    · exact Or.inl (pull B (fun _ hx => hx.1) hB f hf (fun _ hx => hx.2))
    · exact Or.inr (pull C (fun _ hx => hx.1) hC g hg (fun _ hx => hx.2))
  · intro f hf hz
    exact hd f hf (fun x hx => hz x (subset_hull A hx))

/-- Exact two-sided dimension on the full ordinary special fibre suffices;
all component existence, maximality and cone-symmetry fields of the
checkpoint's `InitialComponent` are discharged. -/
theorem initial_of_dimension (lo : AtLeast (infinity V) id 2)
    (hi : ¬AtLeast (infinity V) id 3) : ∃ X, InitialComponent V X := by
  obtain ⟨X,hs,hX,hlo⟩ := prime_seed lo
  exact initial_of_seed hs hX hlo hi

end EAC.ResultI.StrictInitial
end
