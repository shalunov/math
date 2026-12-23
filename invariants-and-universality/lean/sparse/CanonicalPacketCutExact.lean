module
public import BlockIncidenceUnfold

@[expose] public section
open scoped Cardinal
open SimpleGraph SimpleGraph.Walk
universe u
namespace IU.Root.BlockIncidence.PacketCut
noncomputable section

variable {V : Type u}

/-- Countability needs only countable *forward* branching. This is not a
claim that the whole ambient incidence component is countable. -/
def forwardLayer (R : V → V → Prop) (r : V) : ℕ → Set V
  | 0 => {r}
  | n+1 => ⋃ x : forwardLayer R r n, {y | R x.val y}

theorem countable_forwardLayer (R : V → V → Prop) (r : V)
    (hc : ∀ x, {y | R x y}.Countable) (n : ℕ) :
    (forwardLayer R r n).Countable := by
  induction n with
  | zero => exact Set.countable_singleton _
  | succ n ih =>
    let _ := ih.to_subtype
    exact Set.countable_iUnion (fun x : forwardLayer R r n => hc x.val)

theorem forwardLayer_covers {R : V → V → Prop} {r x : V}
    (h : Relation.ReflTransGen R r x) : ∃ n, x ∈ forwardLayer R r n := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | @tail y z _ hStep ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1, Set.mem_iUnion.mpr ⟨⟨y,hn⟩,hStep⟩⟩

theorem forward_cone_countable (R : V → V → Prop) (r : V)
    (hc : ∀ x, {y | R x y}.Countable) :
    {x | Relation.ReflTransGen R r x}.Countable := by
  apply (Set.countable_iUnion (countable_forwardLayer R r hc)).mono
  intro x hx
  exact Set.mem_iUnion.mpr (forwardLayer_covers hx)

structure ParentRelation (V : Type u) where
  R : V → V → Prop
  rank : V → ℕ
  raises : ∀ {x y}, R x y → rank x < rank y
  unique : ∀ {x y z}, R x z → R y z → x = y

variable (A : ParentRelation V)

/-- The root of a cut packet is the first vertex obtained by following
the retained parent relation backward. Finite rank excludes hidden
infinite descent at an uncountable cardinal. -/
def first (x : V) : V := by
  classical
  exact if h : ∃ y, A.R y x then
    first (Classical.choose h)
  else x
termination_by A.rank x
decreasing_by exact A.raises (Classical.choose_spec h)

theorem first_of_edge {x y : V} (h : A.R x y) : first A y = first A x := by
  classical
  conv_lhs => rw [first]
  have he : ∃ z, A.R z y := ⟨x,h⟩
  rw [dite_eq_left he]
  exact congrArg (first A) (A.unique (Classical.choose_spec he) h)

theorem first_to_self (x : V) : Relation.ReflTransGen A.R (first A x) x := by
  classical
  by_cases h : ∃ y, A.R y x
  · let y := Classical.choose h
    have hy : A.R y x := Classical.choose_spec h
    rw [first_of_edge A hy]
    exact Relation.ReflTransGen.tail (first_to_self y) hy
  · conv in first A x => rw [first,dite_eq_right h]
termination_by A.rank x
decreasing_by exact A.raises hy

theorem first_of_forward {x y : V} (h : Relation.ReflTransGen A.R x y) :
    first A y = first A x := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact (first_of_edge A h).trans ih

theorem first_no_parent (x : V) : ¬∃ y, A.R y (first A x) := by
  classical
  by_cases h : ∃ y, A.R y x
  · let y := Classical.choose h
    have hy : A.R y x := Classical.choose_spec h
    rw [first_of_edge A hy]
    exact first_no_parent y
  · have he : first A x = x := by rw [first,dite_eq_right h]
    rwa [he]
termination_by A.rank x
decreasing_by exact A.raises hy

theorem cut_fibers_countable {r : V} (hc : ∀ x, {y | A.R x y}.Countable) :
    {x | first A x = r}.Countable :=
  (forward_cone_countable A.R r hc).mono (fun _ h => h ▸ first_to_self A _)

theorem cutComponent_eq_iff {x y : V} :
    (Relation.EqvGen A.R x y) ↔ first A x = first A y := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact (first_of_edge A h).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h k => exact h.trans k
  · intro h
    have aux {x y : V} (h : Relation.ReflTransGen A.R x y) : Relation.EqvGen A.R x y := by
      induction h with
      | refl => exact .refl _
      | tail _ h ih => exact .trans _ _ _ ih (.rel _ _ h)
    exact .trans _ _ _ (.symm _ _ (aux (first_to_self A x))) (aux (h.symm ▸ first_to_self A y))

open Unfold
variable (G : SimpleGraph V) (r : V) (hG : G.Preconnected) (hf : CycleFree G)

def rootHistory (x : V) : History G r :=
  liftPoint hG (SimpleGraph.Hom.id : G →g G) (fun _ _ h => h) r x

theorem rootHistory_inj : Function.Injective (rootHistory G r hG) :=
  liftPoint_injective hG (SimpleGraph.Hom.id : G →g G) (fun _ _ h => h) r

theorem rootHistory_head (x : V) : (rootHistory G r hG x).head = x := rfl

/-- The orientation of the genuine graph's incidence edges is not a
guessed rank: it is the actual path toward the chosen root. -/
def rootOrientation (allow : V → Prop) : ParentRelation V where
  R x y := allow x ∧ History.IsChild (rootHistory G r hG x) (rootHistory G r hG y)
  rank x := (rootHistory G r hG x).tail.length
  raises h := by have hh := h.2.rank; omega
  unique h k := rootHistory_inj G r hG (h.2.parent_unique k.2)

theorem actual_wrapper_adj {allow : V → Prop} {x y : V}
    (h : (rootOrientation G r hG allow).R x y) : G.Adj x y := by
  have he := h.2.edge
  rwa [rootHistory_head,rootHistory_head] at he

include hf in
theorem full_root_edge_direction {x y : V} (h : G.Adj x y) :
    (rootOrientation G r hG (fun _ => True)).R x y ∨
      (rootOrientation G r hG (fun _ => True)).R y x := by
  have h' := liftPoint_edge hG hf (SimpleGraph.Hom.id : G →g G) (fun _ _ h => h) r h
  exact h'.elim (fun h => Or.inl ⟨trivial,h⟩) (fun h => Or.inr ⟨trivial,h⟩)


include hf in
theorem rootOrientation_parent_exists {x : V} (hx : x ≠ r) :
    ∃ y, (rootOrientation G r hG (fun _ => True)).R y x := by
  classical
  let p := (choosePath hG x r).val
  have hNil : ¬p.Nil := by
    intro h
    have hm := p.end_mem_support
    rw [nil_iff_support_eq.mp h] at hm
    exact hx (List.mem_singleton.mp hm).symm
  let y := p.snd
  have hTy : (choosePath hG y r).val = p.tail :=
    hf.unique_walk_path _ _ (choosePath hG y r).property (choosePath hG x r).property.tail
  rcases full_root_edge_direction G r hG hf (p.adj_snd hNil) with hEdge|hEdge
  · have hWrong := hEdge.2.rank
    have hdep (z : V) : (rootHistory G r hG z).tail.length =
        (choosePath hG z r).val.length := by
      change ((choosePath hG z r).val.map _).support.tail.length = _
      rw [List.length_tail,Walk.length_support,Walk.length_map]
      omega
    rw [hdep,hdep,hTy] at hWrong
    change p.tail.length = p.length + 1 at hWrong
    have hlen := congrArg Walk.length (p.cons_tail_eq hNil)
    simp only [Walk.length_cons] at hlen
    omega
  · exact ⟨y,hEdge⟩

#print axioms rootOrientation_parent_exists

#print axioms forward_cone_countable
#print axioms first_to_self
#print axioms cut_fibers_countable
#print axioms cutComponent_eq_iff
#print axioms full_root_edge_direction

section IncidenceCut
variable {B : Type u} (S : System V B) (root : V) (hConn : S.incidence.Preconnected)

abbrev FullOrientation := rootOrientation S.incidence (.inl root) hConn (fun _ => True)

def ChildTag (x : V) := {b : B // (FullOrientation S root hConn).R (.inl x) (.inr b)}

def childWeight (x : V) : Cardinal.{u} :=
  Cardinal.mk (Σ b : ChildTag S root hConn x, (S.piece b.val).neighborSet x)

def keepParent : V ⊕ B → Prop
  | .inl x => childWeight S root hConn x ≤ ℵ₀
  | .inr _ => True

def packetOrientation : ParentRelation (V ⊕ B) :=
  rootOrientation S.incidence (.inl root) hConn (keepParent S root hConn)

theorem packet_members_countable
    (hCnt : ∀ b, Cardinal.mk (S.members b) ≤ ℵ₀)
    (hNoniso : ∀ b x, x ∈ S.members b → ∃ y, (S.piece b).Adj x y)
    (r : V ⊕ B) :
    {p | first (packetOrientation S root hConn) p = r}.Countable := by
  apply cut_fibers_countable
  have make (x : V) (b : ChildTag S root hConn x) : ∃ y, (S.piece b.val).Adj x y :=
    hNoniso b.val x (actual_wrapper_adj _ _ _ b.property)
  classical
  rintro (x|b)
  · by_cases hLow : childWeight S root hConn x ≤ ℵ₀
    · apply Cardinal.mk_le_aleph0_iff.mp
      let f (y : {y | (packetOrientation S root hConn).R (.inl x) y}) :
          Σ b : ChildTag S root hConn x, (S.piece b.val).neighborSet x := by
        rcases y with ⟨(z|b),hz⟩
        · exact (show False from actual_wrapper_adj _ _ _ hz).elim
        · let d : ChildTag S root hConn x := ⟨b,⟨trivial,hz.2⟩⟩
          exact ⟨d,⟨(make x d).choose,(make x d).choose_spec⟩⟩
      have hFirst (y : {y | (packetOrientation S root hConn).R (.inl x) y}) :
          y.val = Sum.inr (f y).1.val := by
        rcases y with ⟨(z|c),hz⟩
        · exact (show False from actual_wrapper_adj _ _ _ hz).elim
        · rfl
      exact (Cardinal.mk_le_of_injective (f := f) (fun y z h => Subtype.ext
        ((hFirst y).trans ((congrArg (fun p => Sum.inr p.1.val) h).trans (hFirst z).symm)))).trans hLow
    · have hEmpty : {y | (packetOrientation S root hConn).R (.inl x) y} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hLow hy.1
      rw [hEmpty]
      exact Set.countable_empty
  · apply Cardinal.mk_le_aleph0_iff.mp
    let f (y : {y | (packetOrientation S root hConn).R (.inr b) y}) : S.members b := by
      rcases y with ⟨(x|c),hx⟩
      · exact ⟨x,actual_wrapper_adj _ _ _ hx⟩
      · exact (show False from actual_wrapper_adj _ _ _ hx).elim
    have hFirst (y : {y | (packetOrientation S root hConn).R (.inr b) y}) :
        y.val = Sum.inl (f y).val := by
      rcases y with ⟨(x|c),hx⟩
      · rfl
      · exact (show False from actual_wrapper_adj _ _ _ hx).elim
    exact (Cardinal.mk_le_of_injective (f := f) (fun y z h => Subtype.ext
      ((hFirst y).trans ((congrArg (fun p : S.members b => Sum.inl p.val) h).trans (hFirst z).symm)))).trans
      (hCnt b)

theorem cut_keeps_block_to_child (b : B) (x : V)
    (h : (FullOrientation S root hConn).R (.inr b) (.inl x)) :
    first (packetOrientation S root hConn) (.inl x) =
      first (packetOrientation S root hConn) (.inr b) :=
  first_of_edge _ ⟨trivial,h.2⟩

theorem cut_keeps_low_point_to_child (b : B) (x : V)
    (hLow : childWeight S root hConn x ≤ ℵ₀)
    (h : (FullOrientation S root hConn).R (.inl x) (.inr b)) :
    first (packetOrientation S root hConn) (.inr b) =
      first (packetOrientation S root hConn) (.inl x) :=
  first_of_edge _ ⟨hLow,h.2⟩

/-- A child block of a high exit becomes the root of a distinct packet;
the original point is represented only as its external parent slot. -/
theorem cut_high_child_first (b : B) (x : V)
    (hHigh : ℵ₀ < childWeight S root hConn x)
    (h : (FullOrientation S root hConn).R (.inl x) (.inr b)) :
    first (packetOrientation S root hConn) (.inr b) = .inr b := by
  classical
  have hNo : ¬∃ y, (packetOrientation S root hConn).R y (.inr b) := by
    rintro ⟨y,hy⟩
    have he := (FullOrientation S root hConn).unique (show
      (FullOrientation S root hConn).R y (.inr b) from ⟨trivial,hy.2⟩) h
    subst y
    exact (not_le_of_gt hHigh) hy.1
  rw [first,dite_eq_right hNo]

theorem exact_packet_starts (hFree : CycleFree S.incidence)
    {r : V ⊕ B} (hr : first (packetOrientation S root hConn) r = r) :
    r = .inl root ∨ ∃ x b, r = .inr b ∧
      (FullOrientation S root hConn).R (.inl x) (.inr b) ∧
      ℵ₀ < childWeight S root hConn x := by
  by_cases h0 : r = .inl root
  · exact Or.inl h0
  · have hN := first_no_parent (packetOrientation S root hConn) r
    rw [hr] at hN
    obtain ⟨v,hv⟩ := rootOrientation_parent_exists S.incidence (.inl root) hConn hFree h0
    rcases r with (x|b) <;> rcases v with (y|c)
    · exact (show False from actual_wrapper_adj _ _ _ hv).elim
    · exact (hN ⟨.inr c,trivial,hv.2⟩).elim
    · refine Or.inr ⟨y,b,rfl,hv,?_⟩
      exact lt_of_not_ge (fun hy => hN ⟨.inl y,hy,hv.2⟩)
    · exact (show False from actual_wrapper_adj _ _ _ hv).elim

theorem child_tag_le_actual_weight
    (hNoniso : ∀ b x, x ∈ S.members b → ∃ y, (S.piece b).Adj x y) (x : V) :
    Cardinal.mk (ChildTag S root hConn x) ≤ childWeight S root hConn x := by
  classical
  have hw (b : ChildTag S root hConn x) : ∃ y, (S.piece b.val).Adj x y :=
    hNoniso b.val x (actual_wrapper_adj _ _ _ b.property)
  let f (b : ChildTag S root hConn x) :
      Σ b : ChildTag S root hConn x, (S.piece b.val).neighborSet x :=
    ⟨b,⟨(hw b).choose,(hw b).choose_spec⟩⟩
  exact Cardinal.mk_le_of_injective (f := f) (fun _ _ h => congrArg Sigma.fst h)

theorem child_weight_below_degree
    (hTags : ∀ ⦃b c : B⦄ ⦃x y : V⦄, (S.piece b).Adj x y →
      (S.piece c).Adj x y → b = c) (x : V) :
    childWeight S root hConn x ≤ valency S.graph x := by
  let f (p : Σ b : ChildTag S root hConn x, (S.piece b.val).neighborSet x) :
      S.graph.neighborSet x := ⟨p.2.val,S.piece_le p.1.val p.2.property⟩
  apply Cardinal.mk_le_of_injective (f := f)
  rintro ⟨a,y⟩ ⟨b,z⟩ he
  have h : y.val = z.val := congrArg (fun v : S.graph.neighborSet x => v.val) he
  have hzy : (S.piece b.val).Adj x y.val := h ▸ z.property
  have hab : a = b := Subtype.ext (hTags y.property hzy)
  subst b
  have hyz : y = z := Subtype.ext h
  subst z
  rfl

#print axioms exact_packet_starts
#print axioms child_tag_le_actual_weight
#print axioms child_weight_below_degree

#print axioms packet_members_countable
#print axioms cut_keeps_block_to_child
#print axioms cut_keeps_low_point_to_child
#print axioms cut_high_child_first

end IncidenceCut

end
end IU.Root.BlockIncidence.PacketCut
