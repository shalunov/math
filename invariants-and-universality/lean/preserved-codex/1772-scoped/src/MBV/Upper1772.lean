import MBV.Frame1772

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

variable {P : Type u} [Preorder P] {ρ t : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage ρ

/-- Count the adjacency tables. Retain each table on the union of the
conditions on which it agrees with a capped graph, using the empty graph
elsewhere. On a matching condition the identity preserves the whole
neighborhood at every vertex in both directions. -/
theorem Bank.val_upper (hr : ℵ₀ ≤ ρ) (l : Levels ρ) (bank : Bank P ρ t) :
    ∃ (J : Type u) (_ : #J ≤ t) (H : J → BooleanSimpleGraph B V),
      (∀ j, Capped l (H j)) ∧ ∀ G, Capped l G → ∀ p : P, ∃ q ≤ p, ∃ j, ∃ f,
        ValMapAt (condition q) G (H j) f := by
  classical
  have card : #(V × V) = #V := by
    simp only [mk_prod,Cardinal.lift_id,show #V = ρ from mk_ord_toType _,mul_eq_max hr hr,max_self]
  obtain ⟨e⟩ := Cardinal.eq.1 card
  obtain ⟨T,size,cover⟩ := bank
  let bit (j : T) (x y : V) := j.val (e (x,y))
  let good (j : T) := {p : P | ∃ G : BooleanSimpleGraph B V, Capped l G ∧
    ∀ x y, condition p ⊓ G.bit x y = condition p ⊓ bit j x y}
  let mask (j : T) := ⨆ p : good j, condition p.val
  let H (j : T) : BooleanSimpleGraph B V := by
    refine ⟨fun x y => mask j ⊓ bit j x y,?_,?_⟩
    · intro x y
      unfold mask
      rw [iSup_inf_eq,iSup_inf_eq]
      apply iSup_congr
      intro p
      obtain ⟨G,_,h⟩ := p.property
      rw [← h,← h,G.symm]
    · intro x
      unfold mask
      rw [iSup_inf_eq]
      apply bot_unique
      apply iSup_le
      intro p
      obtain ⟨G,_,h⟩ := p.property
      rw [← h,G.loopless,inf_bot_eq]
  have agrees (j : T) (p : P) (hp : p ∈ good j) (x y : V) :
      condition p ⊓ (H j).bit x y = condition p ⊓ bit j x y := by
    have le : condition p ≤ mask j := le_iSup (fun a : good j => condition a.val) ⟨p,hp⟩
    change condition p ⊓ (mask j ⊓ bit j x y) = _
    rw [← inf_assoc,inf_eq_left.2 le]
  refine ⟨T,size,H,?_,?_⟩
  · intro j
    apply (capped_iff l (H j)).2
    intro x p
    by_cases hp : ∃ a : good j, SparseNames.Compatible p a.val
    · obtain ⟨a,q,hqp,hqa⟩ := hp
      obtain ⟨G,hG,h⟩ := a.property
      obtain ⟨r,hrq,k,hk,f,hf,hc⟩ := (capped_iff l G).1 hG x q
      refine ⟨r,hrq.trans hqp,k,hk,f,hf,fun y => ?_⟩
      have eq := (agrees j a.val a.property x y).trans (h x y).symm
      have h' : condition r ⊓ (H j).bit x y = condition r ⊓ G.bit x y := by
        simpa only [← inf_assoc,inf_eq_left.2 (condition_mono (hrq.trans hqa))]
          using congrArg (condition r ⊓ ·) eq
      exact h'.trans_le (hc y)
    · have zero : condition p ⊓ mask j = ⊥ := by
        unfold mask
        rw [inf_iSup_eq]
        exact bot_unique (iSup_le fun a => disjoint_iff_inf_le.1
          (condition_disjoint_of_incompatible fun h => hp ⟨a,h⟩))
      refine ⟨p,le_rfl,0,aleph0_pos.trans_le hr,fun _ _ => ⊥,
        fun _ _ _ _ => disjoint_bot_left,fun y => ?_⟩
      change condition p ⊓ (mask j ⊓ bit j x y) ≤ _
      rw [← inf_assoc,zero,bot_inf_eq]
      exact bot_le
  · intro G hG p
    obtain ⟨q,hq,g,hg,h⟩ := cover (fun a => G.bit (e.symm a).1 (e.symm a).2) p
    let j : T := ⟨g,hg⟩
    have valid (x y : V) : condition q ⊓ G.bit x y = condition q ⊓ bit j x y := by
      have he := h (e (x,y))
      rw [e.symm_apply_apply] at he
      exact he
    have eq (x y : V) : condition q ⊓ G.bit x y = condition q ⊓ (H j).bit x y :=
      (valid x y).trans (agrees j q ⟨G,hG,valid⟩ x y).symm
    let f (x y : V) : B := if x = y then ⊤ else ⊥
    have left (c : B) (x y i : V) (ne : x ≠ y) : c ⊓ f x i ⊓ f y i = ⊥ := by
      by_cases hxi : x = i
      · simp only [f,ite_eq_right (show y ≠ i from ne.symm.trans_eq hxi),inf_bot_eq]
      · simp only [f,ite_eq_right hxi,inf_bot_eq,bot_inf_eq]
    have right (c : B) (x i k : V) (ne : i ≠ k) : c ⊓ f x i ⊓ f x k = ⊥ := by
      by_cases hxi : x = i
      · simp only [f,ite_eq_right (show x ≠ k from hxi.trans_ne ne),inf_bot_eq]
      · simp only [f,ite_eq_right hxi,inf_bot_eq,bot_inf_eq]
    refine ⟨q,hq,j,f,⟨?_,right _,left _,?_⟩,?_⟩
    · intro x
      exact le_iSup_of_le x (by simp only [f,ite_eq_left rfl,le_top])
    · intro x y i k
      by_cases hxi : x = i
      · subst i
        by_cases hyk : y = k
        · subst k
          simpa only [f,ite_eq_left rfl,inf_top_eq] using eq x y
        · simp only [f,ite_eq_right hyk,inf_bot_eq,bot_inf_eq]
      · simp only [f,ite_eq_right hxi,inf_bot_eq,bot_inf_eq]
    · intro x v
      refine ⟨f,?_,left _,right _⟩
      intro y
      apply le_iSup_of_le y
      by_cases hxv : x = v
      · subst v
        simp only [f,ite_eq_left rfl,inf_top_eq,top_inf_eq,← eq x y,inf_le_right]
      · simp only [f,ite_eq_right hxv,inf_bot_eq,bot_inf_eq,bot_le]

#print axioms Bank.val_upper
end MixedBV
end
