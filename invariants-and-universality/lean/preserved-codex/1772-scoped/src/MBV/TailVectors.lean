import MBV.TailUnion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

/-- Restrict the bank to any short index type. In the other direction
fill the unused rows of a request by a fixed value of the target. -/
theorem short_vectors {P I : Type u} [Preorder P] {θ b : Cardinal.{u}}
    (hb : ℵ₀ ≤ b) (fb : FunctionBank P (DeltaCount.Stage θ) (DeltaCount.Stage b) b)
    (hi : #I ≤ θ) : FunctionBank P I (DeltaCount.Stage b) b := by
  classical
  let J := DeltaCount.Stage b
  let K := DeltaCount.Stage θ
  obtain ⟨e⟩ := (Cardinal.le_def I K).mp (hi.trans_eq (mk_ord_toType _).symm)
  obtain ⟨T,size,funT,read⟩ := fb
  let cut (t : T) (i : I) := t.val (e i)
  refine ⟨range cut,mk_range_le.trans size,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨fun i => (funT _ t.property).1 (e i),fun i => (funT _ t.property).2 (e i)⟩
  · intro f hf p
    obtain ⟨z⟩ : Nonempty J :=
      mk_ne_zero_iff.mp ((mk_ord_toType _).trans_ne (aleph0_pos.trans_le hb).ne')
    let row (y : J) : PosetRO P := if y = z then ⊤ else ⊥
    let F := Function.extend e f (fun _ => row)
    have atRow (i : I) : F (e i) = f i := e.injective.extend_apply f (fun _ => row) i
    have hF : Functional F := by
      constructor
      · intro k
        by_cases h : ∃ i, e i = k
        · obtain ⟨i,rfl⟩ := h
          rw [atRow]
          exact hf.1 i
        · unfold F
          rw [Function.extend_apply' _ _ _ h]
          exact top_unique (le_iSup_of_le z (by simp [row]))
      · intro k x y ne
        by_cases h : ∃ i, e i = k
        · obtain ⟨i,rfl⟩ := h
          rw [atRow]
          exact hf.2 i x y ne
        · unfold F
          rw [Function.extend_apply' _ _ _ h]
          rcases eq_or_ne x z with rfl|hn
          · simp [row,Ne.symm ne]
          · simp [row,hn]
    obtain ⟨q,hq,t,ht,eq⟩ := read F hF p
    refine ⟨q,hq,cut ⟨t,ht⟩,mem_range_self _,?_⟩
    intro i y
    rw [← atRow i]
    exact eq (e i) y

/-- Relabel short vectors by any nonempty alphabet of size at most b.
The retraction groups Boolean values in a fiber, so that bank entries
remain total even if some of their labels are outside the injection. -/
theorem menu_vectors {P I X : Type u} [Preorder P] {θ b : Cardinal.{u}}
    (hb : ℵ₀ ≤ b) (fb : FunctionBank P (DeltaCount.Stage θ) (DeltaCount.Stage b) b)
    (hi : #I ≤ θ) (hx : #X ≤ b) [Nonempty X] : FunctionBank P I X b := by
  classical
  let J := DeltaCount.Stage b
  obtain ⟨e⟩ := (Cardinal.le_def X J).mp (hx.trans_eq (mk_ord_toType _).symm)
  let d := Function.invFun e
  have inv (x : X) : d (e x) = x := Function.leftInverse_invFun e.injective x
  let push {A C : Type u} (u : A → C) (f : I → A → PosetRO P) (i : I) (c : C) :=
    ⨆ a : {a // u a = c}, f i a.val
  have hpush {A C : Type u} (u : A → C) (f : I → A → PosetRO P) (hf : Functional f) :
      Functional (push u f) := by
    constructor
    · intro i
      apply top_unique
      apply (hf.1 i).ge.trans
      apply iSup_le
      intro a
      exact le_iSup_of_le (u a) (le_iSup_of_le (⟨a,rfl⟩ : {x // u x = u a}) le_rfl)
    · intro i x y ne
      apply disjoint_iff_inf_le.mpr
      unfold push
      rw [iSup_inf_eq]
      apply iSup_le
      intro a
      rw [inf_iSup_eq]
      apply iSup_le
      intro c
      apply disjoint_iff_inf_le.mp
      exact hf.2 i a.val c.val (fun h =>
        ne (a.property.symm.trans ((congrArg u h).trans c.property)))
  obtain ⟨T,size,funT,read⟩ := short_vectors hb fb hi
  let back (t : T) := push d t.val
  refine ⟨range back,mk_range_le.trans size,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact hpush d _ (funT _ t.property)
  · intro f hf p
    obtain ⟨q,hq,t,ht,eq⟩ := read (push e f) (hpush e f hf) p
    refine ⟨q,hq,back ⟨t,ht⟩,mem_range_self _,?_⟩
    intro i x
    change condition q ⊓ f i x = condition q ⊓ (⨆ v : {v // d v = x}, t i v.val)
    rw [inf_iSup_eq]
    apply le_antisymm
    · apply le_iSup_of_le (⟨e x,inv x⟩ : {v // d v = x})
      apply le_trans _ (eq i (e x)).le
      exact inf_le_inf le_rfl (le_iSup_of_le (⟨x,rfl⟩ : {y // e y = e x}) le_rfl)
    · apply iSup_le
      intro v
      rw [← eq i v.val]
      apply inf_le_inf le_rfl
      apply iSup_le
      intro y
      have h : y.val = x := (inv y.val).symm.trans ((congrArg d y.property).trans v.property)
      exact (congrArg (f i) h).le

#print axioms short_vectors
#print axioms menu_vectors
end MixedBV
end
