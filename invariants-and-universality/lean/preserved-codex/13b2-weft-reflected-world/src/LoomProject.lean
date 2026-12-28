import LoomActual
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

/-- Projection of the joint trace uses only actual pairs in U. -/
def JoinsAt (V : ZFCModel.{0}) {E : ZFCModel.{0}} (j : Inclusion V E)
    (b p x : V.obj) (t : E.obj) :=
  ∃ i, V.mem i V.omega ∧ V.app b i = V.ordered p x ∧ E.mem (j.j i) t

theorem first_null (z : Generic (tripleOrder W) G) (k : Valid V a) :
    V.ordered a (V.ordered V.empty V.empty) ∈ G ↔ a ∈ firstFilter V G := by
  have v := (triple_iff W _ _ _).mpr ⟨k,empty_stock W,fun _ i => (V.laws.empty_spec _ i).elim⟩
  have d := factor_second z
  obtain ⟨q,j⟩ := d.nonempty
  let e := emb (factor_first z)
  obtain ⟨_,m,rfl⟩ := (e.members W.Q _).mp (d.valid _ j)
  obtain ⟨s,K,_,rfl⟩ := split_stock W m
  have u : e.j (V.ordered V.empty V.empty) ∈ secondFilter z := by
    apply d.weaker _ j _
    refine ⟨d.valid _ j,(e.mem _ _).mpr ((stock_pair W _ _).mpr (empty_stock W)),?_⟩
    rw [e.ordered,e.ordered,lift_empty e]
    exact (edge_pair _ _ _ _ _ _ _ _).mpr
      ⟨fun _ i => ((Ext (factor_first z)).laws.empty_spec _ i).elim,
       fun _ i => ((Ext (factor_first z)).laws.empty_spec _ i).elim,
       fun _ i => ((Ext (factor_first z)).laws.empty_spec _ i).elim⟩
  have y := joint_iff (factor_first z) (Y := secondFilter z) v
  rw [factor_eq] at y
  exact y.trans (and_iff_left u)

theorem pair_projection (r : FirstTrace.Roster V U X P) (w : Portion V U W.Q Q)
    (g : FirstMaster V U X P p F f (V.sUnion F)) (z : Generic (tripleOrder W) G)
    (m : V.sUnion F ∈ firstFilter V G) (i : V.mem y Q) :
    y ∈ OnSecond V Q (factor_first z) (secondFilter z) ↔
      ∃ a, V.mem a P ∧ V.ordered a y ∈ G := by
  constructor
  · intro k
    obtain ⟨s,J,l,rfl⟩ := split_stock W ((w _).mp i).2
    obtain ⟨n,d⟩ := hands_inside r w i
    obtain ⟨a,b,c⟩ := in_filter_hand r g.filter n d
    have h := g.filter.sub _ b
    have v := (triple_iff W _ _ _).mpr ⟨r.ok h,l,c⟩
    have j := joint_iff (factor_first z) (Y := secondFilter z) v
    rw [factor_eq] at j
    exact ⟨_,h,j.mpr ⟨(g.trace (factor_first z) m _ h).mpr b,k.2⟩⟩
  rintro ⟨_,_,t⟩
  exact ⟨i,_,_,t,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
