module
public import ConnectedExactPackets

@[expose] public section
open scoped Cardinal
open SimpleGraph SimpleGraph.Walk
universe u
namespace IU.Root.BlockIncidence.MenuCut
open PacketCut PacketJoin CountablePackets
noncomputable section

variable {V B : Type u}

theorem mk_relationLayer_le (R : V → V → Prop) (r : V) (b : Cardinal.{u})
    (hb : ℵ₀ ≤ b) (hNext : ∀ x, Cardinal.mk {y | R x y} ≤ b) (n : ℕ) :
    Cardinal.mk (forwardLayer R r n) ≤ b := by
  induction n with
  | zero =>
    change Cardinal.mk ({r} : Set V) ≤ b
    exact (Cardinal.mk_singleton r).trans_le ((by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans hb)
  | succ n ih =>
    let L := forwardLayer R r n
    let W := Σ x : L, {y | R x.val y}
    let f (y : W) : V := y.2.val
    have hE : forwardLayer R r (n+1) = Set.range f := by
      ext x
      constructor
      · intro h
        change x ∈ ⋃ w : L, {y | R w.val y} at h
        obtain ⟨z,hz⟩ := Set.mem_iUnion.mp h
        exact ⟨⟨z,⟨x,hz⟩⟩,rfl⟩
      · rintro ⟨⟨z,⟨y,hy⟩⟩,rfl⟩
        exact Set.mem_iUnion.mpr ⟨z,hy⟩
    have hS : Cardinal.mk W ≤ b := by
      rw [Cardinal.mk_sigma]
      exact (Cardinal.sum_le_sum (fun x : L => Cardinal.mk {y | R x.val y}) (fun _ => b)
        (fun x => hNext x.val)).trans (by
          rw [Cardinal.sum_const']
          exact (mul_le_mul' ih le_rfl).trans_eq (Cardinal.mul_eq_self hb))
    rw [hE]
    exact Cardinal.mk_range_le.trans hS

theorem mk_forward_cone_le (R : V → V → Prop) (r : V) (b : Cardinal.{u})
    (hb : ℵ₀ ≤ b) (hNext : ∀ x, Cardinal.mk {y | R x y} ≤ b) :
    Cardinal.mk {x | Relation.ReflTransGen R r x} ≤ b := by
  let W := Σ n : ULift.{u} ℕ, forwardLayer R r n.down
  let f (z : W) : V := z.2.val
  have hS : Cardinal.mk W ≤ b := by
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ (fun _ => b) (fun n => mk_relationLayer_le R r b hb hNext _)).trans ?_
    rw [Cardinal.sum_const',Cardinal.mk_uLift,Cardinal.mk_nat,Cardinal.lift_aleph0]
    exact (mul_le_mul' hb le_rfl).trans_eq (Cardinal.mul_eq_self hb)
  have hsub : {x | Relation.ReflTransGen R r x} ⊆ Set.range f := by
    rintro x hx
    obtain ⟨n,hn⟩ := forwardLayer_covers hx
    exact ⟨⟨ULift.up n,⟨x,hn⟩⟩,rfl⟩
  exact (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_range_le.trans hS)

theorem mk_cut_fiber_le (A : ParentRelation V) (r : V) (b : Cardinal.{u})
    (hb : ℵ₀ ≤ b) (hNext : ∀ x, Cardinal.mk {y | A.R x y} ≤ b) :
    Cardinal.mk {x | first A x = r} ≤ b := by
  refine (Cardinal.mk_le_mk_of_subset ?_).trans (mk_forward_cone_le A.R r b hb hNext)
  intro x hx
  exact hx ▸ first_to_self A x

variable (S : System V B) (root : V) (hConn : S.incidence.Preconnected)

def keepBelow (b : Cardinal.{u}) : V ⊕ B → Prop
  | .inl x => childWeight S root hConn x < b
  | .inr _ => True

def cutBelow (b : Cardinal.{u}) : ParentRelation (V ⊕ B) :=
  rootOrientation S.incidence (.inl root) hConn (keepBelow S root hConn b)

def underBlock (r : V ⊕ B) (z : V ⊕ B) : Prop :=
  Relation.ReflTransGen (FullOrientation S root hConn).R r z

theorem forward_bounded_restrict (A : ParentRelation V)
    (r : V) (b : Cardinal.{u}) (hb : ℵ₀ ≤ b)
    (hNext : ∀ x, Relation.ReflTransGen A.R r x → Cardinal.mk {y | A.R x y} ≤ b) :
    Cardinal.mk {x | Relation.ReflTransGen A.R r x} ≤ b := by
  let r' (x y : V) : Prop := Relation.ReflTransGen A.R r x ∧ A.R x y
  have hc (x : V) : Cardinal.mk {y | r' x y} ≤ b := by
    by_cases h : Relation.ReflTransGen A.R r x
    · exact (Cardinal.mk_le_mk_of_subset (fun _ h' => h'.2)).trans (hNext x h)
    · have he : {y | r' x y} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h' => h h'.1)
      rw [he]
      simp
  refine (Cardinal.mk_le_mk_of_subset ?_).trans (mk_forward_cone_le r' r b hb hc)
  intro x hx
  induction hx with
  | refl => exact .refl
  | tail hr he ih => exact .tail ih ⟨hr,he⟩

#print axioms mk_cut_fiber_le
#print axioms forward_bounded_restrict

/-- A whole incoming block contributes exactly its actual incident edges. -/
def incomingSomeEquiv (p : V → Option B) (x : V) {t : B} (h : p x = some t) :
    Incoming S p x ≃ (S.piece t).neighborSet x where
  toFun y := by
    exact (Option.some.inj (y.property.trans h)) ▸ y.val.2
  invFun y := ⟨⟨t,y⟩,h.symm⟩
  left_inv := by rintro ⟨⟨b,y⟩,hy⟩; obtain rfl := Option.some.inj (hy.trans h); rfl
  right_inv := fun _ => rfl

theorem incomingNone_zero (p : V → Option B) (x : V) (h : p x = none) :
    Cardinal.mk (Incoming S p x) = 0 := by
  apply Cardinal.mk_eq_zero_iff.mpr
  exact ⟨fun y => by have he := y.property.trans h; cases he⟩

theorem child_degree_split (hFree : CycleFree S.incidence) (x : V) :
    valency S.graph x =
      Cardinal.mk (Incoming S (incoming (S := S) (root := root) (hConn := hConn)) x) +
        childWeight S root hConn x := by
  rw [actual_degree_split S hFree (incoming (S := S) (root := root) (hConn := hConn))]
  have he := Cardinal.mk_congr (source_out_equiv (S := S) (root := root) (hConn := hConn) hFree x)
  rw [outgoingWeight,he]
  rfl

/-- The strict inequality is needed here for high vertices whose incoming
piece can have the same size as the total degree. Merely bounding block
sizes does not replace the strict *incident* contribution inequality. -/
theorem high_infinite_child_weight (hFree : CycleFree S.incidence) (m : Cardinal.{u})
    (hStrict : ∀ b x, x ∈ S.members b → m < valency S.graph x →
      valency (S.piece b) x < valency S.graph x) {x : V}
    (hx : m < valency S.graph x) (hi : ℵ₀ ≤ valency S.graph x) :
    childWeight S root hConn x = valency S.graph x := by
  let p := incoming (S := S) (root := root) (hConn := hConn)
  have hI : Cardinal.mk (Incoming S p x) < valency S.graph x := by
    cases h : p x with
    | none =>
      rw [incomingNone_zero S p x h]
      exact (Cardinal.aleph0_pos : (0 : Cardinal.{u}) < ℵ₀).trans_le hi
    | some t =>
      rw [Cardinal.mk_congr (incomingSomeEquiv S p x h)]
      exact hStrict t x (actual_wrapper_adj S.incidence (.inl root) hConn
        (actual_parent_iff.mp h.symm)) hx
  have hD := child_degree_split S root hConn hFree x
  have hq : childWeight S root hConn x ≤ valency S.graph x :=
    hD.symm ▸ le_add_self
  apply hq.antisymm
  apply le_of_not_gt
  intro hh
  exact (Cardinal.add_lt_of_lt hi hI hh).ne hD.symm

theorem child_block_bound (hFree : CycleFree S.incidence) (m : Cardinal.{u})
    (hBound : ∀ t x, x ∈ S.members t →
      Cardinal.mk (S.members t) ≤ max m (valency S.graph x) ∧
      (m < valency S.graph x → valency (S.piece t) x < valency S.graph x))
    (hFin : m < ℵ₀ → ∀ t, Cardinal.mk (S.members t) ≤ m) {x : V}
    (t : ChildTag S root hConn x) :
    Cardinal.mk (S.members t.val) ≤ max m (childWeight S root hConn x) := by
  by_cases hm : m < ℵ₀
  · exact (hFin hm _).trans (le_max_left _ _)
  · have h := hBound t.val x (actual_wrapper_adj S.incidence (.inl root) hConn t.property)
    by_cases hh : valency S.graph x ≤ m
    · exact (h.1.trans_eq (max_eq_left hh)).trans (le_max_left _ _)
    · exact h.1.trans (by rw [high_infinite_child_weight S root hConn hFree m
        (fun z y hM => (hBound z y hM).2) (lt_of_not_ge hh)
        ((le_of_not_gt hm).trans (lt_of_not_ge hh).le)])

theorem bounded_forward_from_block (hFree : CycleFree S.incidence) (m b : Cardinal.{u})
    (hb : ℵ₀ ≤ b) (hm : m < b)
    (hBound : ∀ t x, x ∈ S.members t →
      Cardinal.mk (S.members t) ≤ max m (valency S.graph x) ∧
      (m < valency S.graph x → valency (S.piece t) x < valency S.graph x))
    (hFin : m < ℵ₀ → ∀ t, Cardinal.mk (S.members t) ≤ m)
    (hNZ : ∀ t x, x ∈ S.members t → ∃ y, (S.piece t).Adj x y)
    (c : B) (hc : Cardinal.mk (S.members c) ≤ b) :
    Cardinal.mk {z | Relation.ReflTransGen (cutBelow S root hConn b).R (.inr c) z} ≤ b := by
  classical
  let A := cutBelow S root hConn b
  apply forward_bounded_restrict A (.inr c) b hb
  rintro (x|t) hReach
  · by_cases h : childWeight S root hConn x < b
    · let f (t : {z | A.R (.inl x) z}) : ChildTag S root hConn x := by
        rcases t with ⟨(y|t),ht⟩
        · exact (show False from actual_wrapper_adj S.incidence (.inl root) hConn ht).elim
        · exact ⟨t,trivial,ht.2⟩
      have hF (t : {z | A.R (.inl x) z}) : t.val = .inr (f t).val := by
        rcases t with ⟨(y|t),ht⟩
        · exact (show False from actual_wrapper_adj S.incidence (.inl root) hConn ht).elim
        · rfl
      exact (Cardinal.mk_le_of_injective (f := f) (fun t s he =>
        Subtype.ext ((hF t).trans ((congrArg (fun t : ChildTag S root hConn x =>
          Sum.inr t.val) he).trans (hF s).symm)))).trans
          ((child_tag_le_actual_weight S root hConn hNZ x).trans h.le)
    · have he : {z | A.R (.inl x) z} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ hz => h hz.1)
      rw [he]
      simp
  · have hSize : Cardinal.mk (S.members t) ≤ b := by
      cases hReach with
      | refl => exact hc
      | @tail y z hPath hEdge =>
        rcases y with (x|d)
        · exact (child_block_bound S root hConn hFree m hBound hFin ⟨t,trivial,hEdge.2⟩).trans
            (max_le hm.le hEdge.1.le)
        · exact (show False from actual_wrapper_adj S.incidence (.inl root) hConn hEdge).elim
    let f (x : {z | A.R (.inr t) z}) : S.members t := by
      rcases x with ⟨(x|d),hx⟩
      · exact ⟨x,actual_wrapper_adj S.incidence (.inl root) hConn hx⟩
      · exact (show False from actual_wrapper_adj S.incidence (.inl root) hConn hx).elim
    have hF (x : {z | A.R (.inr t) z}) : x.val = .inl (f x).val := by
      rcases x with ⟨(x|d),hx⟩
      · rfl
      · exact (show False from actual_wrapper_adj S.incidence (.inl root) hConn hx).elim
    exact (Cardinal.mk_le_of_injective (f := f) (fun x y he =>
      Subtype.ext ((hF x).trans ((congrArg (fun x : S.members t => Sum.inl x.val) he).trans
        (hF y).symm)))).trans hSize

#print axioms high_infinite_child_weight
#print axioms child_block_bound
#print axioms bounded_forward_from_block

section ExactReadback

variable {W I : Type u} {S : System V B} {T : System W I} (e : S.Map T)
  (ho : OntoMembers e) (p : V → Option B) (q : W → Option I)

def pieceStarEquiv (b : B) (x : V) :
    (S.piece b).neighborSet x ≃ (T.piece (e.tag b)).neighborSet (e.point x) := by
  let f (y : (S.piece b).neighborSet x) : (T.piece (e.tag b)).neighborSet (e.point x) :=
    ⟨e.point y.val,e.mapEdge y.property⟩
  refine Equiv.ofBijective f ⟨fun _ _ h =>
    Subtype.ext (e.point.injective (congrArg Subtype.val h)),?_⟩
  intro y
  obtain ⟨z,hz,he⟩ : y.val ∈ e.point '' S.members b := ho b ▸ (T.supported y.property).2
  have hx : x ∈ S.members b := onto_reflect_mem e ho (T.supported y.property).1
  have hy : (T.piece (e.tag b)).Adj (e.point x) (e.point z) := he.symm ▸ y.property
  exact ⟨⟨z,e.reflectEdge hx hz hy⟩,Subtype.ext he⟩

include ho in
theorem incoming_weight_preserved (x : V) (hp : q (e.point x) = (p x).map e.tag) :
    Cardinal.mk (Incoming S p x) = Cardinal.mk (Incoming T q (e.point x)) := by
  cases h : p x with
  | none =>
    rw [incomingNone_zero S p x h, incomingNone_zero T q _ (hp.trans (by rw [h]; rfl))]
  | some b =>
    have ht : q (e.point x) = some (e.tag b) := hp.trans (by rw [h]; rfl)
    rw [Cardinal.mk_congr (incomingSomeEquiv S p x h),
      Cardinal.mk_congr (incomingSomeEquiv T q (e.point x) ht)]
    exact Cardinal.mk_congr (pieceStarEquiv e ho b x)

theorem parent_eq_iff (x : V) (hp : q (e.point x) = (p x).map e.tag) (b : B) :
    some (e.tag b) = q (e.point x) ↔ some b = p x := by
  rw [hp]
  constructor
  · cases he : p x with
    | none => intro h; simp at h
    | some t => intro h; exact congrArg some (e.tag.injective (Option.some.inj h))
  · intro he
    rw [← he]
    rfl

def outgoingOfFullStar (hT : CycleFree T.incidence)
    (x : V) (hp : q (e.point x) = (p x).map e.tag)
    (hStar : FillsStar S.graph T.graph e.point x) :
    Outgoing S p x ≃ Outgoing T q (e.point x) := by
  let f (a : Outgoing S p x) : Outgoing T q (e.point x) :=
    ⟨⟨e.tag a.val.1,⟨e.point a.val.2.val,e.mapEdge a.val.2.property⟩⟩,
      fun h => a.property ((parent_eq_iff e p q x hp _).mp h)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨⟨t,y⟩,ht⟩ ⟨⟨z,w⟩,hw⟩ hh
    have ht' : t = z := e.tag.injective (congrArg (fun a : Outgoing T q (e.point x) =>
      a.val.1) hh)
    subst z
    have he : y = w := Subtype.ext (e.point.injective (congrArg (fun a : Outgoing T q (e.point x) =>
      a.val.2.val) hh))
    subst w
    rfl
  · rintro ⟨⟨i,⟨y,hy⟩⟩,hi⟩
    have h : y ∈ T.graph.neighborSet (e.point x) := T.piece_le i hy
    rw [← hStar] at h
    obtain ⟨z,hz,rfl⟩ := h
    obtain ⟨t,ht⟩ := iSup_adj.mp hz
    have he : i = e.tag t := InternalSparse.tag_unique T hT hy.ne
      (T.supported hy).1 (T.supported hy).2 (e.mapMem (S.supported ht).1) (e.mapMem (S.supported ht).2)
    subst i
    have hout : some t ≠ p x := fun h => hi ((parent_eq_iff e p q x hp t).mpr h)
    exact ⟨⟨⟨t,⟨z,ht⟩⟩,hout⟩,rfl⟩

theorem outgoing_eq_degree_of_strict (hS : CycleFree S.incidence)
    (x : V) (hi : ℵ₀ ≤ valency S.graph x)
    (hStrict : Cardinal.mk (Incoming S p x) < valency S.graph x) :
    outgoingWeight S p x = valency S.graph x := by
  apply (outgoing_le_degree S hS p x).antisymm
  apply le_of_not_gt
  intro h
  exact (Cardinal.add_lt_of_lt hi hStrict h).ne (actual_degree_split S hS p x).symm

include ho in
/-- Outgoing weights in an onto-block, exact-degree image: finite points
use actual subtraction, protected points use the actual star bijection,
and unprotected infinite points use strict incoming contribution on both
sides. No size hypothesis on the incoming block itself. -/
theorem outgoing_weight_preserved (hT : CycleFree T.incidence) (m : Cardinal.{u})
    (x : V) (hp : q (e.point x) = (p x).map e.tag)
    (hv : valency S.graph x = valency T.graph (e.point x))
    (hs : valency S.graph x ≤ m → FillsStar S.graph T.graph e.point x)
    (hStrict : m < valency S.graph x →
      Cardinal.mk (Incoming S p x) < valency S.graph x) :
    outgoingWeight S p x = outgoingWeight T q (e.point x) := by
  have hS : CycleFree S.incidence := fun _ c hc =>
    hT (c.map e.incidenceHom) (hc.map e.incidenceHom_injective)
  have hI := incoming_weight_preserved e ho p q x hp
  by_cases hFin : valency S.graph x < ℵ₀
  · have hz₁ := actual_degree_split S hS p x
    have hz₂ := actual_degree_split T hT q (e.point x)
    have hh := hz₁.symm.trans (hv.trans hz₂)
    rw [← hI] at hh
    have hIF : Cardinal.mk (Incoming S p x) < ℵ₀ :=
      (show Cardinal.mk (Incoming S p x) ≤ valency S.graph x from hz₁.symm ▸ le_self_add).trans_lt hFin
    apply (Cardinal.add_right_inj_of_lt_aleph0 hIF).mp
    calc
      _ = _ := add_comm _ _
      _ = _ := hh
      _ = _ := add_comm _ _
  · by_cases hLow : valency S.graph x ≤ m
    · exact Cardinal.mk_congr (outgoingOfFullStar e p q hT x hp (hs hLow))
    · have hI' : Cardinal.mk (Incoming T q (e.point x)) < valency T.graph (e.point x) :=
        (hI ▸ hStrict (lt_of_not_ge hLow)).trans_eq hv
      exact (outgoing_eq_degree_of_strict p hS x (le_of_not_gt hFin)
        (hStrict (lt_of_not_ge hLow))).trans (hv.trans
          (outgoing_eq_degree_of_strict q hT (e.point x) (hv ▸ le_of_not_gt hFin) hI').symm)

include ho in
theorem degree_of_recovered_weights (hT : CycleFree T.incidence)
    (x : V) (hp : q (e.point x) = (p x).map e.tag)
    (hw : outgoingWeight S p x = outgoingWeight T q (e.point x)) :
    valency S.graph x = valency T.graph (e.point x) := by
  have hS : CycleFree S.incidence := fun _ c hc =>
    hT (c.map e.incidenceHom) (hc.map e.incidenceHom_injective)
  rw [actual_degree_split S hS p,actual_degree_split T hT q,
    incoming_weight_preserved e ho p q x hp,hw]

#print axioms incoming_weight_preserved
#print axioms outgoing_weight_preserved
#print axioms degree_of_recovered_weights

end ExactReadback

section RootNaturality
open Unfold
variable {W I : Type u} {S : System V B} {T : System W I} (e : S.Map T)
  (r : V) (hS : S.incidence.Preconnected) (hT : T.incidence.Preconnected)
  (hFree : CycleFree T.incidence)

theorem root_rank_path_length {X : Type u} (G : SimpleGraph X) (x r : X)
    (hG : G.Preconnected) (allow : X → Prop) :
    (rootOrientation G r hG allow).rank x = (choosePath hG x r).val.length := by
  change (((choosePath hG x r).val.map (SimpleGraph.Hom.id : G →g G)).support.tail).length = _
  rw [List.length_tail,Walk.length_support,Walk.length_map]
  omega

include hFree in
theorem rooted_rank_preserved (x : V ⊕ B) :
    (FullOrientation T (e.point r) hT).rank (e.incidenceHom x) =
      (FullOrientation S r hS).rank x := by
  rw [root_rank_path_length,root_rank_path_length]
  have he := hFree.unique_walk_path
    ((choosePath hS x (.inl r)).val.map e.incidenceHom)
    (choosePath hT (e.incidenceHom x) (.inl (e.point r))).val
    ((choosePath hS x (.inl r)).property.map e.incidenceHom_injective)
    (choosePath hT (e.incidenceHom x) (.inl (e.point r))).property
  exact (congrArg Walk.length he.symm).trans (Walk.length_map _ _)

include hFree in
theorem rooted_edge_preserved {x y : V ⊕ B} (h : (FullOrientation S r hS).R x y) :
    (FullOrientation T (e.point r) hT).R (e.incidenceHom x) (e.incidenceHom y) := by
  have ha := e.incidenceHom.map_adj (actual_wrapper_adj _ _ _ h)
  rcases full_root_edge_direction T.incidence (.inl (e.point r)) hT hFree ha with ht|ht
  · exact ht
  · have hh := (FullOrientation T (e.point r) hT).raises ht
    rw [rooted_rank_preserved e r hS hT hFree,rooted_rank_preserved e r hS hT hFree] at hh
    exact (hh.not_gt ((FullOrientation S r hS).raises h)).elim

include hFree in
theorem incoming_respects_rooted_map (x : V) :
    incoming (S := T) (root := e.point r) (hConn := hT) (e.point x) =
      (incoming (S := S) (root := r) (hConn := hS) x).map e.tag := by
  cases h : incoming (S := S) (root := r) (hConn := hS) x with
  | some b =>
    exact (actual_parent_iff.mpr (rooted_edge_preserved e r hS hT hFree
      (actual_parent_iff.mp h.symm))).symm
  | none =>
    by_cases hx : x = r
    · subst x
      change incoming (S := T) (root := e.point r) (hConn := hT) (e.point r) = none
      unfold incoming
      refine dite_eq_right ?_
      rintro ⟨b,hb⟩
      have h := (FullOrientation T (e.point r) hT).raises hb
      have hEq : (choosePath hT (.inl (e.point r)) (.inl (e.point r))).val = .nil :=
        hFree.unique_walk_path _ _ (choosePath hT _ _).property Walk.IsPath.nil
      rw [root_rank_path_length,root_rank_path_length,hEq] at h
      exact (Nat.not_lt_zero _) h
    · have hSC : CycleFree S.incidence := fun _ c hc =>
        hFree (c.map e.incidenceHom) (hc.map e.incidenceHom_injective)
      obtain ⟨u,hu⟩ := rootOrientation_parent_exists S.incidence (.inl r) hS hSC
        (fun he => hx (Sum.inl.inj he))
      rcases u with (y|b)
      · exact (show False from actual_wrapper_adj S.incidence (.inl r) hS hu).elim
      · have he' := (actual_parent_iff.mpr hu).trans h
        cases he'

include hFree in
theorem bounded_cut_preserved (b : Cardinal.{u})
    (hW : ∀ x, childWeight S r hS x = childWeight T (e.point r) hT (e.point x))
    {x y : V ⊕ B} (h : (cutBelow S r hS b).R x y) :
    (cutBelow T (e.point r) hT b).R (e.incidenceHom x) (e.incidenceHom y) := by
  refine ⟨?_,(rooted_edge_preserved e r hS hT hFree (show (FullOrientation S r hS).R x y from
    ⟨trivial,h.2⟩)).2⟩
  rcases x with (x|x)
  · change childWeight T (e.point r) hT (e.point x) < b
    exact hW x ▸ h.1
  · trivial

include hFree in
theorem open_packet_reaches_under_map (b : Cardinal.{u})
    (hW : ∀ x, childWeight S r hS x = childWeight T (e.point r) hT (e.point x))
    {x y : V ⊕ B} (h : Relation.ReflTransGen (cutBelow S r hS b).R x y) :
    Relation.ReflTransGen (cutBelow T (e.point r) hT b).R (e.incidenceHom x)
      (e.incidenceHom y) := by
  induction h with
  | refl => exact .refl
  | tail h g ih => exact ih.tail (bounded_cut_preserved e r hS hT hFree b hW g)

#print axioms rooted_rank_preserved
#print axioms incoming_respects_rooted_map
#print axioms open_packet_reaches_under_map

end RootNaturality

end
end IU.Root.BlockIncidence.MenuCut
