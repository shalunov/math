import IdealCategory
import IU254PairTransfer

open Set Function IdealCategory

namespace InvariantsUniversality.LeastSupports.IdealField

variable {J : Set ℕ} (s : SlotIndex J)

def offsetIndex : ℕ ↪o ℕ where
  toFun k := s.2.1 + k
  inj' _ _ := Nat.add_left_cancel
  map_rel_iff' := Nat.add_le_add_iff_left

/-- The inverse of reading the tail is the shift supported by the
actual slot, taken in its own cell. -/
noncomputable def fillTail (t : Shift) : Tail (offsetIndex s) :=
  ⟨slotShift s (fun _ => t) s.1,fun k hk => by
    apply slotShift_outside
    right
    by_contra! h
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h
    exact hk ⟨m,hm.symm⟩⟩

noncomputable def tailChart : Tail (offsetIndex s) ≃ₜ Shift where
  toFun t k := t.val (offsetIndex s k)
  invFun := fillTail s
  left_inv t := by
    apply Subtype.ext
    funext k
    by_cases h : k ∈ range (offsetIndex s)
    · obtain ⟨n,rfl⟩ := h
      exact slotShift_tail s (fun _ n => t.val (offsetIndex s n)) n
    · exact ((fillTail s _).property k h).trans (t.property k h).symm
  right_inv t := funext fun k => slotShift_tail s (fun _ => t) k
  continuous_toFun := continuous_pi fun k =>
    (continuous_apply (offsetIndex s k)).comp continuous_subtype_val
  continuous_invFun := by
    have h : Continuous (fun t : Shift => (fun _ : SlotIndex J => t)) :=
      continuous_pi fun _ => continuous_id
    exact continuous_induced_rng.2
      ((continuous_apply s.1).comp ((continuous_slotShift s).comp h))

theorem move_eq_tailAction (d : Reduced s) (t : Tail (offsetIndex s)) :
    move s.1 d t = tailAction s d (tailChart s t) := by
  refine Prod.ext ?_ rfl
  funext i k
  by_cases h : i = s.1
  · subst i
    simp only [move,update_self,tailAction]
    have he : slotShift s (fun _ => tailChart s t) s.1 k = t.val k :=
      congrFun (congrArg Subtype.val ((tailChart s).symm_apply_apply t)) k
    rw [he]
  · simp only [move,update_of_ne h,tailAction,
      slotShift_outside s (fun _ => tailChart s t) i k (Or.inl h),Bool.xor_false]

variable (hJ : J = {0} ∨ J = univ) (A : Set (Reduced s))
    (hst : ∀ d ∈ A, ∀ t, tailAction s d t ∈ A)

/-- Restore the printed stage at the chosen cell and unread tail. -/
noncomputable def actualStage : Stage J ({i : SlotIndex J // i ≠ s} → Shift) where
  columns := hJ
  cell := s.1
  a := offsetIndex s
  chart := tailChart s
  read _ _ := rfl
  base := A
  stable d hd t := by
    rw [move_eq_tailAction]
    exact hst d hd _

theorem actual_add (d : (actualStage s hJ A hst).D) (t : (actualStage s hJ A hst).V) :
    (d+t).val = tailAction s d.val ((actualStage s hJ A hst).chart t) :=
  move_eq_tailAction s d.val t

theorem actual_add_continuous :
    Continuous (fun q : (actualStage s hJ A hst).D × (actualStage s hJ A hst).V =>
      q.1 + q.2) := by
  apply continuous_induced_rng.2
  simp only [comp_def,actual_add]
  exact (continuous_tailAction s).comp ((continuous_subtype_val.comp continuous_fst).prodMk
    ((actualStage s hJ A hst).chart.continuous.comp continuous_snd))

theorem chart_sub (t u : (actualStage s hJ A hst).V) :
    (actualStage s hJ A hst).chart (u-t) =
      shiftXor ((actualStage s hJ A hst).chart t) ((actualStage s hJ A hst).chart u) := by
  funext k
  rw [(actualStage s hJ A hst).read]
  simp only [shiftXor,(actualStage s hJ A hst).read]
  exact Bool.xor_comm _ _

/-- The binary change of variables in the subgroup chart uses the
same action, with d+t+(u−t) equal to d+u. -/
theorem actual_change {Y : Type} {n : ℕ} (B : Bank (actualStage s hJ A hst) Y n)
    (ξ : Rank) (hInv : ∀ x y, sameP x y → B.I x = B.I y) :
    Nonempty (B.Change ξ) := by
  let S := actualStage s hJ A hst
  let T (d : S.D) (t : Shift) : S.D := d + S.chart.symm t
  have hc : Continuous (fun q : S.D × Shift => T q.1 q.2) :=
    (actual_add_continuous s hJ A hst).comp
      (continuous_fst.prodMk (S.chart.symm.continuous.comp continuous_snd))
  have hinv (d : S.D) (t : Shift) : T (T d t) t = d := by
    apply Subtype.ext
    unfold T
    rw [actual_add,actual_add,tailAction_cancel]
  let e := (Homeomorph.refl S.D).prodCongr (S.chart.prodCongr S.chart)
  let Φ := (e.trans (changeOfVariables T hc hinv)).trans e.symm
  refine ⟨Φ,?_,?_⟩
  · intro d t u
    change (T d (S.chart t),S.chart.symm (S.chart t),
      S.chart.symm (shiftXor (S.chart t) (S.chart u))) = (d+t,t,u-t)
    have he : S.chart (u-t) = shiftXor (S.chart t) (S.chart u) := chart_sub s hJ A hst t u
    rw [← he,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
    unfold T
    rw [Homeomorph.symm_apply_apply]
  · intro d t u
    have hs : d+t+(u-t) = d+u := by
      apply Subtype.ext
      rw [actual_add,actual_add,chart_sub,tailAction_difference,actual_add]
    have hI : B.I d.val.1 = B.I (d+t).val.1 := by
      rw [actual_add]
      exact hInv _ _ (tailAction_sameP s _ _)
    change (∀ i, B.A ξ i (d+t) ∩ B.A ξ i (d+u) ∉ B.I d.val.1) ↔
      ∀ i, B.A ξ i (d+t) ∩ B.A ξ i (d+t+(u-t)) ∉ B.I (d+t).val.1
    rw [hs,hI]

#print axioms actualStage
#print axioms actual_add
#print axioms actual_add_continuous
#print axioms actual_change

end InvariantsUniversality.LeastSupports.IdealField
