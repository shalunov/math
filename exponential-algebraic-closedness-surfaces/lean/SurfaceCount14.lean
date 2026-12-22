module
public import Atlas13
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.SurfaceCount
open EAC.ResultI.Count.HP.Uniform
variable {b : Bool} {I α : Type} {n : ℕ} {U : Set (α → ℂ)}

theorem evalFormat {F : (I → ℝ) → Set (Space n)} (h : Format b F)
    {x : α → I → ℝ} {v : α → Space n} (hx : V b U x) (hv : V b U v) :
    Form b U (fun a => v a ∈ F (x a)) := by
  apply Form.subst_input h id (fun a => (x a,v a))
  rintro _ (⟨_,⟨i,rfl⟩,rfl⟩|⟨_,⟨j,rfl⟩,rfl⟩)
  · exact hx i
  exact hv j

theorem putTerms {s : α → ℝ} {z : α → Space n} (hs : T b U s) (hz : V b U z) :
    V b U (fun a => Local.put (s a) (z a)) := by
  intro i
  cases i using Fin.cases with
  | zero => exact hs
  | succ j => exact hz j

variable {F : (I → ℝ) → Set (Space (n+1))}

def bad (F : (I → ℝ) → Set (Space (n+1))) (x : I → ℝ) : Set (Space n) :=
  {z | (interior {y : ℝ | Local.put y z ∈ F x}).Nonempty}

def SliceGraph (b : Bool) (g : (I → ℝ) → Space n → ℝ) :=
  ∀ {α : Type} {U : Set (α → ℂ)} {x : α → I → ℝ} {z : α → Space n} {y : α → ℝ},
    V b U x → V b U z → T b U y → Form b U (fun a => g (x a) (z a) = y a)

def sliceRel (F : (I → ℝ) → Set (Space (n+1))) (w : I ⊕ Fin n → ℝ) (_ y : ℝ) :=
  Local.put y (w ∘ Sum.inr) ∈ F (w ∘ Sum.inl)

theorem sliceRel_def (hf : Format b F) : Rel b (sliceRel F) := by
  intro α U w t y hw _ hy
  exact evalFormat hf (x := fun a => w a ∘ Sum.inl) (fun i => hw (.inl i))
    (putTerms hy (z := fun a => w a ∘ Sum.inr) (fun i => hw (.inr i)))

theorem bad_def (hf : Format b F) : Format b (bad F) := by
  let W := joint (parameters I) (vars n)
  let P := fun (w : I ⊕ Fin n → ℝ) y => sliceRel F w 0 y
  have hp : Test b P := by
    intro α U w y hw hy
    exact sliceRel_def hf hw (c 0) hy
  let w := fun (a : (I → ℝ) × Space n) => Sum.elim a.1 a.2
  have hw : V b W w := by
    rintro (i|j)
    · exact .var (.inl ⟨_,⟨i,rfl⟩,rfl⟩)
    exact .var (.inr ⟨_,⟨j,rfl⟩,rfl⟩)
  exact ex (fun a y => y ∈ interior {v | P (w a) v}) (inside (P := P) hp (wv hw) (fresh b _))

/-- Finite-selector cover, uniform jointly in the external parameter and all coordinates of the
base point. No regularity or jet claim about a selector is implicit here. -/
theorem sheets [Fintype I] (u : Scalar b) (hf : Format b F) :
    ∃ K : ℕ, ∃ g : Fin K → (I → ℝ) → Space n → ℝ, (∀ i, SliceGraph b (g i)) ∧
      ∀ x z y, Local.put y z ∈ F x → z ∈ bad F x ∨ ∃ i, g i x z = y := by
  let R := sliceRel F
  have hr : Rel b R := sliceRel_def hf
  obtain ⟨K,hK⟩ := parameter_bound u (R := R) hr
  obtain ⟨g,hg,cover⟩ := ranks K (R := R) hr
  refine ⟨K,fun i x z => g i (Sum.elim x z) 0,?_,?_⟩
  · intro i α U x z y hx hz hy
    apply hg i (x := fun a => Sum.elim (x a) (z a)) (t := fun _ => 0) _ (c 0) hy
    rintro (j|j)
    · exact hx j
    exact hz j
  intro x z y hy
  by_cases h : z ∈ bad F x
  · exact Or.inl h
  apply Or.inr
  exact cover (Sum.elim x z) 0 (hK _ _ (not_nonempty_iff_eq_empty.mp h)) y hy

theorem semialgebraic_sheets [Fintype I] (hf : Format false F) :
    ∃ K : ℕ, ∃ g : Fin K → (I → ℝ) → Space n → ℝ, (∀ i, SliceGraph false (g i)) ∧
      ∀ x z y, Local.put y z ∈ F x → z ∈ bad F x ∨ ∃ i, g i x z = y :=
  sheets scalar_false hf

/-- A thick base can occur only over a lower-dimensional set. In the restricted analytic
language this uses scalar tameness, not a chart or a parametrization hypothesis. -/
theorem bad_interior (u : Local.Unary) (hf : Format true F) (x : I → ℝ)
    (hd : DimLE n (F x)) : interior (bad F x) = ∅ := by
  have hx : Local.Def (F x) := Local.fiber_def hf x
  let P := fun (z : Space n) (y : ℝ) => Local.put y z ∈ F x
  have hs : Local.sectionSet P = F x := by
    ext z
    change Local.put (z 0) (Fin.tail z) ∈ F x ↔ _
    rw [Local.put,Fin.cons_self_tail]
  have h0 : interior (Local.sectionSet P) = ∅ := by
    rw [hs]
    simpa only [Function.Embedding.refl_apply,Function.comp_def,Set.image_id'] using
      hd (Function.Embedding.refl (Fin (n+1)))
  have hfin := Local.generic_finite u (Local.thin_all u n) (P := P) (Local.binary_put hx) h0
  by_contra h
  obtain ⟨z,hb,hz⟩ := Local.inside_residual isOpen_interior (nonempty_iff_ne_empty.mpr h) hfin
  have hne := (interior_subset hb : z ∈ bad F x)
  obtain ⟨a,d,had,hs'⟩ := isOpen_interior.exists_Ioo_subset hne
  exact Ioo_infinite had (hz.subset (hs'.trans interior_subset))

/-- In equal ambient and projection dimensions the only coordinate projections are
permutations, so empty interior gives exactly the dimension bound required by UnitCharts. -/
theorem lower_of_empty {S : Set (Space (n+1))} (h : interior S = ∅) : DimLE n S := by
  intro e
  let f := fun z : Space (n+1) => z ∘ e
  have hc : Continuous f := continuous_pi fun j => continuous_apply (e j)
  have hi : Function.Injective f := by
    intro z y hz
    funext i
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective e.injective i
    exact congrFun hz j
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨y,_,hy⟩ := (interior_subset hz : z ∈ f '' S)
  have sub : f ⁻¹' interior (f '' S) ⊆ S := by
    intro v hv
    obtain ⟨v',h',eq⟩ := (interior_subset hv : f v ∈ f '' S)
    exact hi eq ▸ h'
  have hy' : y ∈ interior S := interior_maximal sub (isOpen_interior.preimage hc)
    (show f y ∈ interior (f '' S) from hy ▸ hz)
  rw [h] at hy'
  exact hy'

theorem bad_lower {F : (I → ℝ) → Set (Space (n+2))} (u : Local.Unary)
    (hf : Format true F) (x : I → ℝ) (hd : DimLE (n+1) (F x)) :
    DimLE n (bad F x) := lower_of_empty (bad_interior u hf x hd)

end EAC.ResultI.Count.HP.Uniform.SurfaceCount
end
