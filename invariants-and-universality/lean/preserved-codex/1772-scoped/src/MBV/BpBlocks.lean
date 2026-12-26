import MBV.BpBlocksGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 350000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {ρ : Cardinal.{u}} {P I : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "S" => DeltaCount.Stage

open TwinBlocks

/-- The whole two-sided guest, transferred by a bijection to the checked
stage. The marked right anchor is taken at the least level and works for
all the coordinates of this tuple at once. -/
theorem bip_blocks (hr : ρ.IsSingular) (l : Levels ρ) (b : I → Cardinal.{u})
    (hi : ∀ i, ℵ₀ ≤ b i) (lt : ∀ i, b i < ρ) (hw : ∀ i, #I ≤ b i)
    (cof : ∀ t < ρ, ∃ i, t < b i) (G : ∀ i, BooleanSimpleGraph B (S (b i))) :
    ∃ X : BooleanSimpleGraph B (S ρ), Capped l X ∧ Nonempty (BipLayout X) ∧
      Nonempty (BipBlockRead b G X) := by
  have halves := many hi lt cof hw hr.aleph0_le
  obtain ⟨e⟩ := (Cardinal.eq (α := Point b) (β := S ρ)).mp
    ((point_size halves hr.aleph0_le).trans (mk_ord_toType _).symm)
  let X : BooleanSimpleGraph B (S ρ) :=
    ⟨fun x y => (graph G).bit (e.symm x) (e.symm y),
      fun _ _ => (graph G).symm _ _,fun _ => (graph G).loopless _⟩
  have bit (x y : Point b) : X.bit (e x) (e y) = (graph G).bit x y := by
    simp only [X,Equiv.symm_apply_apply]
  have size (x : Point b) : #{y | X.bit (e x) y ≠ ⊥} ≤ b x.2.1 := by
    have sub : {y | X.bit (e x) y ≠ ⊥} ⊆ e '' {y | (graph G).bit x y ≠ ⊥} := by
      intro y hy
      obtain ⟨z,rfl⟩ := e.surjective y
      exact ⟨z, fun h => hy ((bit x z).trans h),rfl⟩
    exact (mk_le_mk_of_subset sub).trans (mk_image_le.trans (support G hi hw x))
  have cap : Capped l X := by
    apply capped_of_small
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    exact (size y).trans_lt (lt _)
  obtain ⟨i₀,_⟩ := cof 0 hr.pos
  obtain ⟨_,⟨m,rfl⟩,least⟩ := wellFounded_lt.has_min (range b) ⟨b i₀,mem_range_self i₀⟩
  have minle (i : I) : b m ≤ b i := le_of_not_gt (least _ (mem_range_self i))
  have ne (i : I) : Nonempty (S (b i)) := mk_ne_zero_iff.mp
    ((mk_ord_toType _).trans_ne (aleph0_pos.trans_le (hi i)).ne')
  let anchor (s : Bool) (i : I) : Point b := (s,⟨i,none⟩)
  let old (s : Bool) (i : I) (x : S (b i)) : Point b := (s,⟨i,some (.inl x)⟩)
  have pair (i : I) (x y : S (b i)) :
      X.bit (e (old false i x)) (e (old true i y)) = (G i).bit x y := by
    rw [bit]
    simp [graph,old,cross]
  have fill (x : Point b) : ∃ f : S (b x.2.1) ↪ S ρ, ∀ y, X.bit (e x) (f y) = ⊤ := by
    let f (y : S (b x.2.1)) := e (!x.1,⟨x.2.1,some (.inr y)⟩)
    have inj : Function.Injective f := by
      intro y z h
      have a := congrArg Prod.snd (e.injective h)
      exact Sum.inr.inj (Option.some.inj (eq_of_heq (Sigma.mk.inj a).2))
    exact ⟨⟨f,inj⟩,fun y => (bit x _).trans (padding G x y)⟩
  refine ⟨X,cap,⟨fun x => (e.symm x).1,?_,?_,?_⟩,?_⟩
  · intro x y h
    exact ite_eq_left h
  · intro x y h
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    simp only [Equiv.symm_apply_apply] at h
    obtain ⟨j,hj⟩ := cof (max (b u.2.1) (b v.2.1)) (max_lt (lt _) (lt _))
    refine ⟨e (anchor (!u.1) j), (bit u _).trans
      (high_anchor G u j ((le_max_left _ _).trans hj.le)),?_⟩
    rw [h,bit]
    exact high_anchor G v j ((le_max_right _ _).trans hj.le)
  · obtain ⟨x⟩ := ne m
    refine ⟨e (old false m x),e (old true m x),?_,(pair m x x).trans ((G m).loopless x)⟩
    simp [old]
  · refine ⟨e (anchor true m),fun i => e (anchor false i),fun i => e (anchor true i),
      fun i x => e (old false i x),fun i x => e (old true i x),?_,?_,?_,?_,?_,pair,
      fun i => (size _).trans (minle i),fun i => size _,fun i => size _,
      fun i => fill (anchor false i),fun i => fill (anchor true i)⟩
    · intro i x y h
      have a := congrArg Prod.snd (e.injective h)
      exact Sum.inl.inj (Option.some.inj (eq_of_heq (Sigma.mk.inj a).2))
    · intro i
      rw [bit]
      rfl
    · intro i
      rw [bit]
      rfl
    · intro i x
      rw [bit]
      simp [graph,anchor,old,cross]
    · intro i x
      rw [bit]
      simp [graph,anchor,old,cross]

#check bip_blocks
#print axioms bip_blocks
end MixedBV
end
