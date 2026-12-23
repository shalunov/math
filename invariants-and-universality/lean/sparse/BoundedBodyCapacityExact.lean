module
public import InfiniteMenuIndexExact
public import ActualOpenPacketCodeExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar.Body
open OpenMenu MenuNormalization CountablePackets PacketCut PacketJoin MenuCut
open IU.ValencyUpper
noncomputable section
variable {κ m b θ : Cardinal.{u}} {P : Palette.{u}} (A : Packet P κ m b)

theorem actual_degree_le (hθ : ℵ₀ ≤ θ) (hb : b ≤ Order.succ θ)
    (hC : ∀ t, Cardinal.mk (A.sys.members t) ≤ θ) (x : A.points) :
    valency A.sys.graph x ≤ θ := by
  by_cases hp : x = A.parent
  · subst x
    exact Order.lt_succ_iff.mp (A.parentBelow.trans_le hb)
  have hin : Cardinal.mk (Incoming A.sys A.inTag x) ≤ θ := by
    cases he : A.inTag x with
    | none => rw [incomingNone_zero A.sys A.inTag x he]; exact zero_le
    | some t =>
      rw [Cardinal.mk_congr (incomingSomeEquiv A.sys A.inTag x he)]
      exact (Cardinal.mk_le_mk_of_subset (fun y hy => (A.sys.supported hy).2)).trans (hC t)
  have hout : outgoingWeight A.sys A.inTag x ≤ θ := by
    cases he : A.exit x with
    | none => exact Order.lt_succ_iff.mp ((A.insideBelow x hp he).trans_le hb)
    | some d => exact (A.exitTerminal x d he).trans_le zero_le
  rw [actual_degree_split A.sys A.acyclic A.inTag]
  exact (add_le_add hin hout).trans_eq (Cardinal.add_eq_self hθ)

theorem actual_carrier_le (ha : ℵ₀ ≤ θ) (hb : b ≤ Order.succ θ)
    (hC : ∀ t, Cardinal.mk (A.sys.members t) ≤ θ) :
    Cardinal.mk A.points ≤ θ := by
  have hh := mk_forward_cone_le A.sys.graph.Adj A.parent θ ha (actual_degree_le A ha hb hC)
  have hAll : {x | Relation.ReflTransGen A.sys.graph.Adj A.parent x} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact (reachable_iff_reflTransGen _ _).mp (A.sys.graphReach_of_incidence A.whole A.clears
      (A.connected (.inl A.parent) (.inl x)))
  rwa [hAll,Cardinal.mk_univ] at hh

def edgePair (t : A.tags) : A.points × A.points :=
  ((A.whole t).hasEdge.choose,(A.whole t).hasEdge.choose_spec.choose)

theorem edgePair_spec (t : A.tags) : (A.sys.piece t).Adj (edgePair A t).1 (edgePair A t).2 :=
  (A.whole t).hasEdge.choose_spec.choose_spec

theorem edgePair_inj : Function.Injective (edgePair A) := by
  intro x y h
  have hx := edgePair_spec A x
  have hy := edgePair_spec A y
  rw [← h] at hy
  exact InternalSparse.tag_unique A.sys A.acyclic hx.ne
    (A.sys.supported hx).1 (A.sys.supported hx).2 (A.sys.supported hy).1 (A.sys.supported hy).2

theorem actual_tags_le (hθ : ℵ₀ ≤ θ) (hb : b ≤ Order.succ θ)
    (hC : ∀ t, Cardinal.mk (A.sys.members t) ≤ θ) : Cardinal.mk A.tags ≤ θ := by
  have hm := actual_carrier_le A hθ hb hC
  apply (Cardinal.mk_le_of_injective (edgePair_inj A)).trans
  simp only [Cardinal.mk_prod,Cardinal.lift_id]
  exact (mul_le_mul' hm hm).trans_eq (Cardinal.mul_eq_self hθ)

#print axioms actual_carrier_le
#print axioms actual_tags_le
end
end IU.Root.BlockIncidence.WholeStar.Body
