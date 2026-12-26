import MBV.BpStarLayout

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 450000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {ρ : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "I" => Index ρ
namespace StarCover

variable (l : Levels ρ) (Y : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ))
    (e : Points ρ ≃ DeltaCount.Stage ρ)

/-- The ordinary part of an anchor's neighborhood is an initial level.
At ordinary points use the given local enumeration. -/
theorem ordinary (hY : Capped l Y) (s : Side ρ) (p : P) :
    ∃ q ≤ p, ∃ T : Type u, #T < ρ ∧ ∃ g : T → V → B,
      (∀ i x y, x ≠ y → Disjoint (g i x) (g i y)) ∧
      ∀ y, condition q ⊓ between l Y s (.inr y) ≤ ⨆ i, g i y := by
  rcases s with i|x
  · let T := {x // l.rank x ≤ i}
    let g (t : T) (y : V) : B := if y = t.val then ⊤ else ⊥
    refine ⟨p,le_rfl,T,l.small i,g,?_,?_⟩
    · intro t x y hn
      rcases eq_or_ne x t.val with h|h
      · simp [g,h,hn.symm.trans_eq h]
      · simp [g,h]
    · intro y
      by_cases hy : l.rank y ≤ i
      · exact le_iSup_of_le (⟨y,hy⟩ : T) (by simp [g])
      · simp [between,hy]
  · obtain ⟨q,hq,k,hk,g,single,cover⟩ := (capped_iff l Y).mp hY x p
    exact ⟨q,hq,DeltaCount.Stage k,(mk_ord_toType _).trans_lt hk,g,single,cover⟩

/-- Enlarge the local list by all opposite anchors. This adds only cf ρ slots. -/
theorem capped (hr : ρ.IsSingular) (hY : Capped l Y) : Capped l (graph l Y e) := by
  apply (capped_iff l _).mpr
  intro v p
  obtain ⟨⟨c,s⟩,rfl⟩ := e.surjective v
  obtain ⟨q,hq,T,ht,g,single,cov⟩ := ordinary l Y hY s p
  let J := I ⊕ T
  have small : #J < ρ := by
    unfold J
    simp only [mk_sum,Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hr.aleph0_le ((mk_ord_toType _).trans_lt hr.cof_ord_lt) ht
  let f : J → Side ρ → B
    | .inl i, .inl j => if i = j then ⊤ else ⊥
    | .inr t, .inr y => g t y
    | _, _ => ⊥
  have unique (j : J) (x y : Side ρ) (ne : x ≠ y) : Disjoint (f j x) (f j y) := by
    rcases j with i|t
    · rcases x with r|z
      · rcases y with u|w
        · have h : r ≠ u := fun e => ne (congrArg Sum.inl e)
          rcases eq_or_ne i r with rfl|n
          · simp [f,h]
          · simp [f,n]
        · exact disjoint_bot_right
      · exact disjoint_bot_left
    · rcases x with r|z
      · exact disjoint_bot_left
      · rcases y with u|w
        · exact disjoint_bot_right
        · exact single t z w (fun e => ne (congrArg Sum.inr e))
  let push (j : J) (v : V) : B := if c = (e.symm v).1 then ⊥ else f j (e.symm v).2
  obtain ⟨idx⟩ := (Cardinal.eq (α := DeltaCount.Stage #J) (β := J)).mp (mk_ord_toType _)
  refine ⟨q,hq,#J,small,fun i => push (idx i),?_,?_⟩
  · intro i x y ne
    obtain ⟨⟨d,u⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨b,w⟩,rfl⟩ := e.surjective y
    simp only [push,e.symm_apply_apply]
    by_cases hd : c = d
    · rw [ite_eq_left hd]
      exact disjoint_bot_left
    by_cases hb : c = b
    · rw [ite_eq_left hb]
      exact disjoint_bot_right
    rw [ite_eq_right hd,ite_eq_right hb]
    have db : d = b := by cases c <;> cases d <;> cases b <;> simp_all only [ne_eq,not_true_eq_false]
    exact unique _ _ _ (fun eq => ne (by rw [db,eq]))
  · intro y
    obtain ⟨⟨d,u⟩,rfl⟩ := e.surjective y
    rw [edge]
    by_cases hd : c = d
    · rw [ite_eq_left hd,inf_bot_eq]
      exact bot_le
    simp only [push,e.symm_apply_apply,ite_eq_right hd]
    rcases u with j|y
    · exact le_iSup_of_le (idx.symm (.inl j)) (by simp [f])
    · apply (cov y).trans
      refine iSup_le fun t => le_iSup_of_le (idx.symm (.inr t)) ?_
      simp [f]

#print axioms ordinary
#print axioms capped
end StarCover
end MixedBV
end
