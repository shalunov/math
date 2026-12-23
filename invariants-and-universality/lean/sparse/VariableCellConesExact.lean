module
public import ActualOpenPacketCodeExact
public import VariableSourceFrameExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.VariableSourcePacket
open PacketCut PacketJoin MenuCut Unfold OpenMenu ConeCoding VariablePacketCut ActualVariableCut MenuNormalization
noncomputable section
variable {V B : Type u} (S : System V B) (root : V) (hConn : S.incidence.Preconnected)
variable (b₀ : Cardinal.{u}) (hFree : CycleFree S.incidence)

structure RootBridge where
  first : B
  forward : (orient S root hConn).R (.inl root) (.inr first)
  unique : ∀ t, root ∈ S.members t → t = first
  size : Cardinal.mk (S.members first) = 2
  degree : valency S.graph root = 1

variable (R : RootBridge S root hConn)
local notation "Key₀" => Key S root hConn b₀
local notation "st" => cutCell S root hConn b₀
local notation "k" => VariableSourceFrame.key S root hConn b₀
local notation "Q" => orient S root hConn

include hFree in
theorem root_no_predecessor : ¬∃ x, (Q).R x (.inl root) := by
  rintro ⟨x,h⟩
  have hR : (choosePath hConn (.inl root) (.inl root)).val = .nil :=
    hFree.unique_walk_path _ _ (choosePath hConn _ _).property Walk.IsPath.nil
  have hn := (Q).raises h
  unfold orient at hn
  rw [root_rank_path_length,root_rank_path_length,hR] at hn
  exact (Nat.not_lt_zero _ hn).elim

include hFree in
theorem root_state :
    st (.inl root) = (⟨.inl root,b₀⟩ : Cell (V ⊕ B)) :=
  cell_root Q (weightRule S root hConn b₀) (root_no_predecessor S root hConn hFree)

theorem key_eq_cell {i : Key₀} {x : V ⊕ B} :
    k x = i ↔ st x = st i.val := by
  constructor
  · intro he
    exact (VariableSourceFrame.head_state S root hConn b₀ x).symm.trans (by rw [he])
  · intro he
    exact Subtype.ext ((congrArg Cell.head he).trans i.property)

include hFree R in
theorem rooted_cone (hb : ℵ₀ ≤ b₀) {z : V ⊕ B} :
    Relation.ReflTransGen (cutBelow S root hConn b₀).R (.inl root) z ↔
      z = .inl root ∨ InCone S root hConn b₀ R.first z := by
  have hOne := child_weight_below_degree S root hConn (fun {_ _ _ _} a d =>
    InternalSparse.tag_unique S hFree a.ne (S.supported a).1 (S.supported a).2
      (S.supported d).1 (S.supported d).2) root
  have hSmall : childWeight S root hConn root < b₀ :=
    hOne.trans_lt (R.degree.symm ▸ (Cardinal.one_lt_aleph0.trans_le hb))
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with he|⟨t,ht,hTail⟩
    · exact Or.inl he.symm
    · rcases t with (x|t)
      · exact (show False from actual_wrapper_adj S.incidence (.inl root) hConn ht).elim
      · have ht' := R.unique t (actual_wrapper_adj S.incidence (.inl root) hConn ht)
        exact Or.inr (ht' ▸ hTail)
  · rintro (rfl|h)
    · exact .refl
    · exact (Relation.ReflTransGen.single ⟨hSmall,R.forward.2⟩).trans h

structure Choice (i : Key₀) where
  tag : B
  parent : V
  hP : (Q).R (.inl parent) (.inr tag)
  pointCell : ∀ x : V, k (.inl x) = i ∨ VariableSourceFrame.External S root hConn b₀ i x ↔
    InCone S root hConn (st i.val).scale tag (.inl x) ∨ x = parent
  tagCell : ∀ t : B, k (.inr t) = i ↔ InCone S root hConn (st i.val).scale tag (.inr t)
  parentCell : (i.val = .inl root ∧ parent = root ∧ tag = R.first) ∨
    (i.val = .inr tag ∧ (st i.val).scale = childWeight S root hConn parent ∧
      (st (.inl parent)).scale ≤ (st i.val).scale)
  startBound : Cardinal.mk (S.members tag) ≤ (st i.val).scale
  parentBelow : valency (S.piece tag) parent < (st i.val).scale

include hFree R in
def choice {P : Palette.{u}} {κ m : Cardinal.{u}} (L : Laws S P κ m)
    (hm : m < b₀) (hb : ℵ₀ ≤ b₀) (i : Key₀) :
    Choice S root hConn b₀ R i := by
  have hB : b₀ ≤ (st i.val).scale := scale_ge_start S root hConn b₀ i.val
  have hLegal (t : B) (x : V) (h : x ∈ S.members t) :
      Cardinal.mk (S.members t) ≤ max m (valency S.graph x) ∧
      (m < valency S.graph x → valency (S.piece t) x < valency S.graph x) := by
    simpa only [L.clears t] using (L.legal t).2.2 x (L.clears t ▸ h)
  have hFin (hf : m < ℵ₀) (t : B) : Cardinal.mk (S.members t) ≤ m :=
    (L.clears t).symm ▸ (L.legal t).2.1 hf
  have hCone (z : V ⊕ B) :
      k z = i ↔ Relation.ReflTransGen (cutBelow S root hConn (st i.val).scale).R i.val z :=
    key_eq_cell S root hConn b₀ |>.trans (true_cone_of_key S root hConn b₀ i.property)
  by_cases hi : i.val = .inl root
  · have hb' : (st i.val).scale = b₀ := by rw [hi,root_state S root hConn b₀ hFree]
    have hx (z : V ⊕ B) : k z = i ↔ z = .inl root ∨ InCone S root hConn b₀ R.first z := by
      have hh := hCone z
      rw [hb',hi] at hh
      exact hh.trans (rooted_cone S root hConn b₀ hFree R hb)
    refine ⟨R.first,root,R.forward,?_,?_,Or.inl ⟨hi,rfl,rfl⟩,?_,?_⟩
    · intro x
      have hn : ¬VariableSourceFrame.External S root hConn b₀ i x := by
        intro h
        unfold VariableSourceFrame.External at h
        rw [hi] at h
        exact root_no_predecessor S root hConn hFree ⟨_,h⟩
      rw [or_iff_left hn,hx,hb',Sum.inl.injEq,or_comm]
    · intro t
      rw [hx,hb']
      simp
    · rw [R.size,hb']
      exact (show (2 : Cardinal.{u}) ≤ ℵ₀ by simp).trans hb
    · have hL : valency (S.piece R.first) root ≤ valency S.graph root :=
        Cardinal.mk_le_mk_of_subset (fun _ h => S.piece_le _ h)
      rw [R.degree] at hL
      exact hL.trans_lt (hb'.symm ▸ Cardinal.one_lt_aleph0.trans_le hb)
  · let Ex := parent_of_nonroot_key S root hConn b₀ hFree i hi
    let x := Ex.choose
    let t := Ex.choose_spec.choose
    have ht := Ex.choose_spec.choose_spec.1
    have hP := Ex.choose_spec.choose_spec.2.1
    have hScale := Ex.choose_spec.choose_spec.2.2.1
    have hQ := Ex.choose_spec.choose_spec.2.2.2
    have hMem : x ∈ S.members t := actual_wrapper_adj S.incidence (.inl root) hConn hP
    have hqD := child_weight_below_degree S root hConn (fun {_ _ _ _} a d =>
      InternalSparse.tag_unique S hFree a.ne (S.supported a).1 (S.supported a).2
        (S.supported d).1 (S.supported d).2) x
    have hHigh : m < valency S.graph x := hm.trans_le (hB.trans (hQ.trans_le hqD))
    have hInf : ℵ₀ ≤ valency S.graph x := hb.trans (hB.trans (hQ.trans_le hqD))
    have hCoin := high_infinite_child_weight S root hConn hFree m
      (fun t x h => (hLegal t x h).2) hHigh hInf
    refine ⟨t,x,hP,?_,?_,Or.inr ⟨ht,hQ,hScale⟩,?_,?_⟩
    · intro y
      have hY : VariableSourceFrame.External S root hConn b₀ i y ↔ y = x := by
        unfold VariableSourceFrame.External
        rw [ht]
        exact ⟨fun hy => Sum.inl.inj ((Q).unique hy hP),fun h => h.symm ▸ hP⟩
      refine or_congr ((hCone _).trans ?_) hY
      rw [ht]
      rfl
    · intro a
      refine (hCone _).trans ?_
      rw [ht]
      rfl
    · rw [hQ,← max_eq_right (hm.le.trans (hB.trans_eq hQ))]
      exact child_block_bound S root hConn hFree m hLegal hFin ⟨t,hP⟩
    · rw [hQ,hCoin]
      exact (hLegal t x hMem).2 hHigh

#print axioms choice
end
end IU.Root.BlockIncidence.VariableSourcePacket
