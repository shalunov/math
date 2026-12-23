module
public import InternalSparseBlocks

@[expose] public section
open scoped Cardinal
open SimpleGraph SimpleGraph.Walk
universe u
namespace IU.Root.BlockIncidence.PacketGraft
noncomputable section

/-- Vertices have a unique owner packet. A nonroot packet has one external
parent slot, identified with one actual owned point of an earlier packet. -/
structure Graft (I : Type u) (X B : I → Type u) where
  localSys : ∀ i, System (X i) (B i)
  port : ∀ i, Option (X i)
  index : I → ℕ
  up : I → Option (Σ j, {x : X j // some x ≠ port j})
  proper : ∀ {i j} {x : {x : X j // some x ≠ port j}}, up i = some ⟨j,x⟩ →
    index j < index i
  port_iff : ∀ i, (port i).isSome = (up i).isSome

namespace Graft
variable {I : Type u} {X B : I → Type u} (D : Graft I X B)
abbrev Owned (i : I) := {x : X i // some x ≠ D.port i}
abbrev Points := Σ i, Owned D i
abbrev Tags := Σ i, B i

theorem exists_up {i : I} {x : X i} (h : some x = D.port i) :
    ∃ y, D.up i = some y := by
  have he : (D.up i).isSome = true := by rw [← D.port_iff,← h]; rfl
  cases hu : D.up i with
  | none => simp [hu] at he
  | some y => exact ⟨y,rfl⟩

def point (i : I) (x : X i) : D.Points := by
  classical
  exact if h : some x = D.port i then Classical.choose (exists_up D h) else ⟨i,⟨x,h⟩⟩

theorem point_owned {i : I} (x : D.Owned i) : point D i x.val = ⟨i,x⟩ :=
  dite_eq_right x.property

theorem point_external {i : I} {x : X i} (h : some x = D.port i) :
    D.up i = some (point D i x) := by
  rw [point,dite_eq_left h]
  exact Classical.choose_spec (exists_up D h)

theorem point_strict_index {i : I} {x : X i} (h : some x = D.port i) :
    D.index (point D i x).1 < D.index i := D.proper (point_external D h)

theorem point_injective (i : I) : Function.Injective (point D i) := by
  intro x y he
  by_cases hx : some x = D.port i
  · by_cases hy : some y = D.port i
    · exact Option.some.inj (hx.trans hy.symm)
    · have hh : (point D i y).1 = i := congrArg Sigma.fst (point_owned D ⟨y,hy⟩)
      have hl := point_strict_index D hx
      rw [he,hh] at hl
      exact (lt_irrefl _ hl).elim
  · by_cases hy : some y = D.port i
    · have hh : (point D i x).1 = i := congrArg Sigma.fst (point_owned D ⟨x,hx⟩)
      have hl := point_strict_index D hy
      rw [← he,hh] at hl
      exact (lt_irrefl _ hl).elim
    · rw [point_owned D ⟨x,hx⟩,point_owned D ⟨y,hy⟩] at he
      exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj he).2)

def pointIn (i : I) : X i ↪ D.Points := ⟨point D i,point_injective D i⟩

/-- Each packet block uses the actual induced local copy, including the
external vertex with an earlier owner. No other points are identified. -/
def gluedSystem : System D.Points (Tags (B := B)) where
  members b := pointIn D b.1 '' (D.localSys b.1).members b.2
  piece b := ((D.localSys b.1).piece b.2).map (pointIn D b.1)
  supported := by
    intro b x y h
    obtain ⟨u,v,hu,rfl,rfl⟩ := (SimpleGraph.map_adj (pointIn D b.1) _ _ _).mp h
    exact ⟨⟨u,((D.localSys b.1).supported hu).1,rfl⟩,⟨v,((D.localSys b.1).supported hu).2,rfl⟩⟩

theorem glued_mem_exact (i : I) (b : B i) (x : X i) :
    pointIn D i x ∈ (gluedSystem D).members ⟨i,b⟩ ↔ x ∈ (D.localSys i).members b := by
  constructor
  · rintro ⟨y,hy,he⟩
    exact point_injective D i he ▸ hy
  · exact fun hx => ⟨x,hx,rfl⟩

theorem glued_local_edges_exact (i : I) (b : B i) (x y : X i) :
    ((gluedSystem D).piece ⟨i,b⟩).Adj (pointIn D i x) (pointIn D i y) ↔
      ((D.localSys i).piece b).Adj x y := by
  change (((D.localSys i).piece b).map (pointIn D i)).Adj (pointIn D i x) (pointIn D i y) ↔ _
  rw [SimpleGraph.map_adj]
  exact ⟨fun ⟨u,v,h,hu,hv⟩ => point_injective D i hu ▸ point_injective D i hv ▸ h,
    fun h => ⟨x,y,h,rfl,rfl⟩⟩

theorem glued_members_countable
    (h : ∀ i b, Cardinal.mk ((D.localSys i).members b) ≤ ℵ₀)
    (b : Tags (B := B)) : Cardinal.mk ((gluedSystem D).members b) ≤ ℵ₀ := by
  change Cardinal.mk (pointIn D b.1 '' (D.localSys b.1).members b.2) ≤ ℵ₀
  exact Cardinal.mk_image_le.trans (h b.1 b.2)

theorem glued_card_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hI : Cardinal.mk I ≤ κ)
    (h : ∀ i, Cardinal.mk (X i) ≤ ℵ₀) :
    Cardinal.mk D.Points ≤ κ := by
  rw [Cardinal.mk_sigma]
  calc
    _ ≤ Cardinal.sum (fun _ : I => κ) :=
      Cardinal.sum_le_sum _ _ (fun i => ((Cardinal.mk_subtype_le _).trans (h i)).trans hκ)
    _ = Cardinal.mk I * κ := Cardinal.sum_const' _ _
    _ ≤ κ*κ := mul_le_mul' hI le_rfl
    _ = κ := Cardinal.mul_eq_self hκ

/-- A foreign packet can meet the actual star at this point only through
its unique external slot, which must point to this exact owned vertex. -/
theorem foreign_point_requires_up {i j : I} {x : D.Owned i} {y : X j}
    (hij : j ≠ i) (h : pointIn D j y = ⟨i,x⟩) : D.up j = some ⟨i,x⟩ := by
  by_cases hy : some y = D.port j
  · exact (point_external D hy).trans (congrArg some h)
  · have hh := congrArg Sigma.fst (h.symm.trans (point_owned D ⟨y,hy⟩))
    exact (hij hh.symm).elim

/-- If no child packet attaches to an owned point, its *entire actual
global star* comes from its own packet, even with infinitely many other
packets grafted elsewhere. In particular the incoming block is not dropped. -/
theorem closed_owned_star {i : I} (x : D.Owned i)
    (hNo : ∀ j, D.up j ≠ some ⟨i,x⟩) :
    FillsStar (D.localSys i).graph (gluedSystem D).graph (pointIn D i) x.val := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨b,hb⟩ := iSup_adj.mp hy
    exact iSup_adj.mpr ⟨⟨i,b⟩,(glued_local_edges_exact D i b x.val y).mpr hb⟩
  · intro y hy
    obtain ⟨⟨j,b⟩,hb⟩ := iSup_adj.mp hy
    change (((D.localSys j).piece b).map (pointIn D j)).Adj (pointIn D i x.val) y at hb
    obtain ⟨z,w,hzw,hx,hw⟩ := (SimpleGraph.map_adj (pointIn D j) _ _ _).mp hb
    have hj : j = i := by
      by_contra he
      exact hNo j (foreign_point_requires_up D he (hx.trans (point_owned D x)))
    subst j
    have he : z = x.val := point_injective D i hx
    subst z
    exact ⟨w,iSup_adj.mpr ⟨b,hzw⟩,hw⟩

/-- The port-to-owner equation is exact for every accepted child packet. -/
theorem incoming_slot_identification {i j : I} {y : X i} (x : D.Owned j)
    (hPort : D.port i = some y) (hUp : D.up i = some ⟨j,x⟩) :
    pointIn D i y = pointIn D j x.val := by
  have he := Option.some.inj ((point_external D hPort.symm).symm.trans hUp)
  exact he.trans (point_owned D x).symm

#print axioms point_injective
#print axioms glued_mem_exact
#print axioms glued_local_edges_exact
#print axioms glued_members_countable
#print axioms closed_owned_star
#print axioms incoming_slot_identification

end Graft

namespace Graft
open Unfold
variable {I : Type u} {X B : I → Type u} (D : Graft I X B)

def localIncidenceIn (i : I) : (D.localSys i).incidence ↪g (gluedSystem D).incidence where
  toFun x := Sum.map (pointIn D i) (Sigma.mk i) x
  inj' := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (point_injective D i (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)
  map_rel_iff' := by
    rintro (x|x) (y|y)
    · exact Iff.rfl
    · exact glued_mem_exact D i y x
    · exact glued_mem_exact D i x y
    · exact Iff.rfl

section Acyclicity

variable (locRoot : ∀ i, X i) (locConn : ∀ i, (D.localSys i).incidence.Preconnected)

def localHistory (i : I) (v : X i ⊕ B i) :
    History (D.localSys i).incidence (.inl (locRoot i)) :=
  liftPoint (locConn i) (SimpleGraph.Hom.id : _ →g _) (fun _ _ h => h) (.inl (locRoot i)) v

def localRank (i : I) (v : X i ⊕ B i) : ℕ :=
  (localHistory D locRoot locConn i v).tail.length

theorem localRank_root (i : I) (hFree : CycleFree (D.localSys i).incidence) :
    localRank D locRoot locConn i (.inl (locRoot i)) = 0 := by
  classical
  unfold localRank localHistory liftPoint History.ofPath
  change ((choosePath (locConn i) (Sum.inl (locRoot i)) (Sum.inl (locRoot i))).val.map _).support.tail.length = 0
  have h := hFree.unique_walk_path (choosePath (locConn i) (Sum.inl (locRoot i)) (Sum.inl (locRoot i))).val
    .nil (choosePath (locConn i) _ _).property (by simp)
  rw [h]
  rfl

def baseRank (i : I) : ℕ := by
  exact match h : D.up i with
  | none => 0
  | some ⟨j,x⟩ => baseRank j + localRank D locRoot locConn j (.inl x.val)
termination_by D.index i
decreasing_by exact D.proper h

theorem baseRank_at_port {i j : I} {x : D.Owned j} (h : D.up i = some ⟨j,x⟩) :
    baseRank D locRoot locConn i = baseRank D locRoot locConn j +
      localRank D locRoot locConn j (.inl x.val) := by
  rw [baseRank,h]

def joinedRank : D.Points ⊕ (Tags (B := B)) → ℕ
  | .inl ⟨i,x⟩ => baseRank D locRoot locConn i + localRank D locRoot locConn i (.inl x.val)
  | .inr ⟨i,b⟩ => baseRank D locRoot locConn i + localRank D locRoot locConn i (.inr b)

variable (hFree : ∀ i, CycleFree (D.localSys i).incidence)
variable (hPortRoot : ∀ i, D.port i = some (locRoot i) ∨ D.port i = none)

include hFree hPortRoot in
theorem joinedRank_local (i : I) (v : X i ⊕ B i) :
    joinedRank D locRoot locConn (localIncidenceIn D i v) =
      baseRank D locRoot locConn i + localRank D locRoot locConn i v := by
  cases v with
  | inr b => rfl
  | inl x =>
    change joinedRank D locRoot locConn (.inl (point D i x)) = _
    by_cases hx : some x = D.port i
    · obtain h|h := hPortRoot i
      · have he : x = locRoot i := Option.some.inj (hx.trans h)
        subst x
        obtain ⟨⟨j,y⟩,hy⟩ := exists_up D hx
        have hp : point D i (locRoot i) = ⟨j,y⟩ :=
          Option.some.inj ((point_external D hx).symm.trans hy)
        rw [hp,joinedRank,localRank_root D locRoot locConn i (hFree i),Nat.add_zero]
        exact (baseRank_at_port D locRoot locConn hy).symm
      · rw [h] at hx
        cases hx
    · rw [point_owned D ⟨x,hx⟩]
      rfl

include hFree in
theorem localEdge_direction (i : I) {v w : X i ⊕ B i}
    (h : (D.localSys i).incidence.Adj v w) :
    History.IsChild (localHistory D locRoot locConn i v) (localHistory D locRoot locConn i w) ∨
    History.IsChild (localHistory D locRoot locConn i w) (localHistory D locRoot locConn i v) :=
  liftPoint_edge (locConn i) (hFree i) (SimpleGraph.Hom.id : _ →g _) (fun _ _ h => h) _ h

include hFree in
theorem local_smaller_parent_unique (i : I) {v w z : X i ⊕ B i}
    (hv : (D.localSys i).incidence.Adj v z) (hw : (D.localSys i).incidence.Adj w z)
    (hv' : localRank D locRoot locConn i v ≤ localRank D locRoot locConn i z)
    (hw' : localRank D locRoot locConn i w ≤ localRank D locRoot locConn i z) : v = w := by
  have direction (a : X i ⊕ B i) (ha : (D.localSys i).incidence.Adj a z)
      (ha' : localRank D locRoot locConn i a ≤ localRank D locRoot locConn i z) :
      History.IsChild (localHistory D locRoot locConn i a) (localHistory D locRoot locConn i z) := by
    rcases localEdge_direction D locRoot locConn hFree i ha with h|h
    · exact h
    · have he := h.rank
      unfold localRank at ha'
      omega
  have he := (direction v hv hv').parent_unique (direction w hw hw')
  exact congrArg (fun p : History _ (Sum.inl (locRoot i)) => p.head) he

include hFree hPortRoot in
theorem localEdge_distinct_ranks (i : I) {v w : X i ⊕ B i}
    (h : (D.localSys i).incidence.Adj v w) :
    joinedRank D locRoot locConn (localIncidenceIn D i v) ≠
      joinedRank D locRoot locConn (localIncidenceIn D i w) := by
  rw [joinedRank_local D locRoot locConn hFree hPortRoot,joinedRank_local D locRoot locConn hFree hPortRoot]
  rcases localEdge_direction D locRoot locConn hFree i h with h|h
  all_goals
    have he := h.rank
    unfold localRank
    omega

include hFree hPortRoot in
theorem glued_smaller_parent_unique {v w z}
    (hv : (gluedSystem D).incidence.Adj v z) (hw : (gluedSystem D).incidence.Adj w z)
    (hv' : joinedRank D locRoot locConn v ≤ joinedRank D locRoot locConn z)
    (hw' : joinedRank D locRoot locConn w ≤ joinedRank D locRoot locConn z) : v = w := by
  rcases z with (⟨i,p⟩|⟨i,b⟩)
  · rcases v with (v|⟨j,b⟩) <;> rcases w with (w|⟨k,c⟩)
    · exact hv.elim
    · exact hv.elim
    · exact hw.elim
    let owned : D.Points := ⟨i,p⟩
    have belongs (l : I) (d : B l) (h : (gluedSystem D).incidence.Adj (.inr ⟨l,d⟩) (.inl owned))
        (hle : joinedRank D locRoot locConn (.inr ⟨l,d⟩) ≤
          joinedRank D locRoot locConn (.inl owned)) : l = i := by
      obtain ⟨y,hy,hy'⟩ := h
      by_cases hp' : some y = D.port l
      · obtain hr|hr := hPortRoot l
        · have he : y = locRoot l := Option.some.inj (hp'.trans hr)
          subst y
          have hyEq : localIncidenceIn D l (.inl (locRoot l)) = .inl owned := congrArg Sum.inl hy'
          have hTag : localIncidenceIn D l (.inr d) = .inr ⟨l,d⟩ := rfl
          rw [← hyEq,← hTag,joinedRank_local D locRoot locConn hFree hPortRoot,
            joinedRank_local D locRoot locConn hFree hPortRoot,
            localRank_root D locRoot locConn l (hFree l),Nat.add_zero] at hle
          have hPos : localRank D locRoot locConn l (.inr d) ≠ 0 := by
            intro hz
            have HH := localEdge_distinct_ranks D locRoot locConn hFree hPortRoot l
              ((D.localSys l).pointPiece hy)
            rw [joinedRank_local D locRoot locConn hFree hPortRoot,
              joinedRank_local D locRoot locConn hFree hPortRoot,
              localRank_root D locRoot locConn l (hFree l),hz] at HH
            exact HH rfl
          exact (hPos (Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left
            (hle.trans_eq (Nat.add_zero _).symm)))).elim
        · rw [hr] at hp'
          cases hp'
      · exact congrArg Sigma.fst ((point_owned D ⟨y,hp'⟩).symm.trans hy')
    have hj := belongs j b hv hv'
    have hk := belongs k c hw hw'
    subst j
    subst k
    have ph : localIncidenceIn D i (.inl p.val) = .inl owned :=
      congrArg Sum.inl (point_owned D p)
    have hv0 : localIncidenceIn D i (.inr b) = .inr ⟨i,b⟩ := rfl
    have hw0 : localIncidenceIn D i (.inr c) = .inr ⟨i,c⟩ := rfl
    rw [← ph,← hv0,joinedRank_local D locRoot locConn hFree hPortRoot,
      joinedRank_local D locRoot locConn hFree hPortRoot] at hv'
    rw [← ph,← hw0,joinedRank_local D locRoot locConn hFree hPortRoot,
      joinedRank_local D locRoot locConn hFree hPortRoot] at hw'
    have hb : (D.localSys i).incidence.Adj (.inr b) (.inl p.val) :=
      (localIncidenceIn D i).map_adj_iff.mp (by rw [hv0,ph]; exact hv)
    have hc : (D.localSys i).incidence.Adj (.inr c) (.inl p.val) :=
      (localIncidenceIn D i).map_adj_iff.mp (by rw [hw0,ph]; exact hw)
    have he := local_smaller_parent_unique D locRoot locConn hFree i hb hc
      (Nat.le_of_add_le_add_left hv') (Nat.le_of_add_le_add_left hw')
    exact congrArg (fun b : B i => (Sum.inr ⟨i,b⟩ : D.Points ⊕ Tags (B := B))) (Sum.inr.inj he)
  · rcases v with (v|v) <;> rcases w with (w|w)
    · obtain ⟨a,ha,rfl⟩ := hv
      obtain ⟨c,hc,rfl⟩ := hw
      change joinedRank D locRoot locConn (localIncidenceIn D i (.inl a)) ≤
        joinedRank D locRoot locConn (localIncidenceIn D i (.inr b)) at hv'
      change joinedRank D locRoot locConn (localIncidenceIn D i (.inl c)) ≤
        joinedRank D locRoot locConn (localIncidenceIn D i (.inr b)) at hw'
      simp only [joinedRank_local D locRoot locConn hFree hPortRoot] at hv' hw'
      have he := local_smaller_parent_unique D locRoot locConn hFree i
        ((D.localSys i).pointPiece ha) ((D.localSys i).pointPiece hc)
        (Nat.le_of_add_le_add_left hv') (Nat.le_of_add_le_add_left hw')
      exact congrArg (fun a : X i => Sum.inl (pointIn D i a)) (Sum.inl.inj he)
    · exact hw.elim
    · exact hv.elim
    · exact hv.elim

include locConn hFree hPortRoot in
theorem glued_incidence_cycleFree : CycleFree (gluedSystem D).incidence := by
  classical
  intro x p hp
  let rank := joinedRank D locRoot locConn
  have maxFor (l : List (D.Points ⊕ Tags (B := B))) (h : l ≠ []) :
      ∃ v ∈ l, ∀ w ∈ l, rank w ≤ rank v := by
    induction l with
    | nil => exact (h rfl).elim
    | cons a l ih =>
      by_cases hl : l = []
      · subst l
        exact ⟨a,by simp,by simp⟩
      · obtain ⟨v,hv,hvM⟩ := ih hl
        by_cases hA : rank a ≤ rank v
        · refine ⟨v,List.mem_cons_of_mem _ hv,fun w hw => ?_⟩
          rcases List.mem_cons.mp hw with rfl|hw
          · exact hA
          · exact hvM _ hw
        · refine ⟨a,List.mem_cons_self,fun w hw => ?_⟩
          rcases List.mem_cons.mp hw with rfl|hw
          · exact le_rfl
          · exact (hvM _ hw).trans (le_of_not_ge hA)
  obtain ⟨v,hv,hMax⟩ := maxFor p.support p.support_ne_nil
  let q := p.rotate v hv
  have hq : q.IsCycle := hp.rotate hv
  have ha : q.snd ∈ p.support := (mem_support_rotate_iff p v hv).mp (q.getVert_mem_support 1)
  have hb : q.penultimate ∈ p.support :=
    (mem_support_rotate_iff p v hv).mp (q.getVert_mem_support (q.length-1))
  exact hq.snd_ne_penultimate (glued_smaller_parent_unique D locRoot locConn hFree hPortRoot
    (q.adj_snd hq.not_nil).symm (q.adj_penultimate hq.not_nil) (hMax _ ha) (hMax _ hb))

#print axioms glued_incidence_cycleFree

end Acyclicity
end Graft

end
end IU.Root.BlockIncidence.PacketGraft
