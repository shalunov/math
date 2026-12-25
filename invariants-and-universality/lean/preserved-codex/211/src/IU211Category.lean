import IU211CatCore
import IU211CatDensity

/-! The two category actions in Least-Supports.tex §2.1.1, lines 85–96 and 152–164. -/
open Set Function Filter Topology TopologicalSpace
open InvariantsUniversality.RowPermutation
noncomputable section
namespace InvariantsUniversality.RowCore
variable {κ : Type*} {part : ℕ → κ} {S : Set ℕ} {B : Set Ω}

/-- One family gives the homeomorphism of pairs for KU and the individual
homeomorphisms for invariance modulo meagre sets. -/
private structure Joint {H : Type*} [TopologicalSpace H] (a : H → Ω → Ω) where
  b : H → Ω → Ω
  back : ∀ g x, b g (a g x) = x
  forth : ∀ g x, a g (b g x) = x
  ca : Continuous (fun p : H × Ω => a p.1 p.2)
  cb : Continuous (fun p : H × Ω => b p.1 p.2)

private def Joint.warp {H : Type*} [TopologicalSpace H] {a : H → Ω → Ω} (c : Joint a) :
    Ω × H ≃ₜ Ω × H where
  toFun z := (a z.2 z.1,z.2)
  invFun z := (c.b z.2 z.1,z.2)
  left_inv z := Prod.ext (c.back z.2 z.1) rfl
  right_inv z := Prod.ext (c.forth z.2 z.1) rfl
  continuous_toFun := (c.ca.comp continuous_swap).prodMk continuous_snd
  continuous_invFun := (c.cb.comp continuous_swap).prodMk continuous_snd

private def Joint.fixed {H : Type*} [TopologicalSpace H] {a : H → Ω → Ω} (c : Joint a) (g : H) :
    Ω ≃ₜ Ω where
  toFun := a g
  invFun := c.b g
  left_inv := c.back g
  right_inv := c.forth g
  continuous_toFun := c.ca.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := c.cb.comp (continuous_const.prodMk continuous_id)

private def jointFlip : Joint flip := ⟨flip,flip_invol,flip_invol,flip_cont,flip_cont⟩

private def jointPerm (part : ℕ → κ) : Joint (fun g : G part => act (permOf g)) where
  b g := act (permOf g).symm
  back g x := funext fun i => congrArg x ((permOf g).apply_symm_apply i)
  forth g x := funext fun i => congrArg x ((permOf g).symm_apply_apply i)
  ca := continuous_act part
  cb := continuous_pi fun i => continuous_at_index
    (f := fun p : G part × Ω => p.2) (g := fun p => p.1.val.2 i) continuous_snd
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst).snd)

/-- Even the subgroup flipping finitely many bits in total suffices for zero–one. -/
theorem cat_flip_zero_finite (m : MeasurableSet B) (dep : DependsOn (fun x => x ∈ B) Sᶜ)
    (inv : ∀ g : ℕ → ℕ, (∀ i ∈ S, g i = 0) → {i | g i ≠ 0}.Finite →
      ∀ᵇ x, flip g x ∈ B ↔ x ∈ B) : B ∈ residual Ω ∨ Bᶜ ∈ residual Ω := by
  apply cat_zero m dep
  refine Eventually.of_forall fun x y V o v => ?_
  have e : flip (fun _ => 0) x = x := by funext i j; simp [flip]
  obtain ⟨g,hg,fin,t⟩ := flip_hit x y (fun _ => 0) S o (by rwa [e])
  exact ⟨jointFlip.fixed g, inv g hg fin,t⟩

theorem cat_flip_zero (m : MeasurableSet B) (dep : DependsOn (fun x => x ∈ B) Sᶜ)
    (inv : ∀ g : ℕ → ℕ, (∀ i ∈ S, g i = 0) → ∀ᵇ x, flip g x ∈ B ↔ x ∈ B) :
    B ∈ residual Ω ∨ Bᶜ ∈ residual Ω := cat_flip_zero_finite m dep fun g hg _ => inv g hg

/-- Finite permutations in the respective parts, fixing the specified head. -/
theorem cat_perm_zero_finite (inf : ∀ i, {j | part j = part i}.Infinite) (fin : S.Finite)
    (m : MeasurableSet B) (dep : DependsOn (fun x => x ∈ B) Sᶜ)
    (inv : ∀ σ : Perm, (∀ i, part (σ i) = part i) → (∀ i ∈ S, σ i = i) →
      {i | σ i ≠ i}.Finite → ∀ᵇ x, act σ x ∈ B ↔ x ∈ B) :
    B ∈ residual Ω ∨ Bᶜ ∈ residual Ω := by
  apply cat_zero m dep
  filter_upwards [visits_residual inf] with x hx
  intro y V o v
  let g : G part := ofPerm (Equiv.refl _) fun _ => rfl
  obtain ⟨h,hf,hfin,t⟩ := perm_hit hx y g fin.toFinset o (by rw [fin.coe_toFinset]; exact v)
  exact ⟨(jointPerm part).fixed h,
    inv _ h.property.2.2 (fun i hi => hf i (fin.mem_toFinset.mpr hi)) hfin,t⟩

theorem cat_perm_zero (inf : ∀ i, {j | part j = part i}.Infinite) (fin : S.Finite)
    (m : MeasurableSet B) (dep : DependsOn (fun x => x ∈ B) Sᶜ)
    (inv : ∀ σ : Perm, (∀ i, part (σ i) = part i) → (∀ i ∈ S, σ i = i) →
      ∀ᵇ x, act σ x ∈ B ↔ x ∈ B) : B ∈ residual Ω ∨ Bᶜ ∈ residual Ω :=
  cat_perm_zero_finite inf fin m dep fun σ hp hf _ => inv σ hp hf

variable {f : Ω → C} {A : Ω → Set C}

theorem cat_flip_capture (mf : Measurable f) (ca : ∀ x, (A x).Countable)
    (inv : ∀ g x, A (flip g x) = A x) (mem : ∀ᵇ x, f x ∈ A x) :
    ∀ᵇ x, ∃ F : Window, ∀ᵇ y, f (mix F x y) = f x := by
  refine cat_capture ?_ jointFlip.warp (fun _ _ => rfl) mf ca inv mem
  refine Eventually.of_forall fun x g U o u => ?_
  obtain ⟨F,hF⟩ := flip_neighborhood U g o u
  refine ⟨F,fun y V vo v => ?_⟩
  obtain ⟨h,e,_,hv⟩ := flip_hit x y g F vo v
  exact ⟨h,hF h e,hv⟩

theorem cat_perm_capture (inf : ∀ i, {j | part j = part i}.Infinite)
    (mf : Measurable f) (ca : ∀ x, (A x).Countable)
    (inv : ∀ σ : Perm, (∀ i, part (σ i) = part i) → ∀ x, A (act σ x) = A x)
    (mem : ∀ᵇ x, f x ∈ A x) : ∀ᵇ x, ∃ F : Window, ∀ᵇ y, f (mix F x y) = f x := by
  refine cat_capture (a := fun g : G part => act (permOf g)) ?_
    (jointPerm part).warp (fun _ _ => rfl) mf ca (fun g => inv _ g.property.2.2) mem
  filter_upwards [visits_residual inf] with x hx
  intro g U o u
  obtain ⟨F,hF⟩ := perm_neighborhood U g o u
  refine ⟨F,fun y V vo v => ?_⟩
  obtain ⟨h,e,_,hv⟩ := perm_hit hx y g F vo v
  exact ⟨h,hF h e,hv⟩

end InvariantsUniversality.RowCore
