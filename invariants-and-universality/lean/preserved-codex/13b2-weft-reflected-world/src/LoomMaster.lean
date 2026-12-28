import LoomInduced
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

open Fragment
/-- Both induced filters, for each starting pair. No ambient maximality
or elementarity is needed. The second filter meets every dense set that
is the value of a name in the original transitive candidate. -/
def LiftPair (W : Stock V) (U X P Q S p x F f R u L : V.obj) :=
  FirstMaster V U X P p F f (V.sUnion F) ∧ Read.Evaluation V U F R u ∧
  Edges V X Q (V.sUnion F) L ∧
  Refines (tripleOrder W) (V.ordered (V.sUnion F) x) (V.ordered p x) ∧
  (∀ N, V.mem N U → Maximal V Q L (V.app u N) → PacketData W U X P Q S F (V.app u N)) ∧
  ∀ {G}, ∀ h : Generic (tripleOrder W) G, V.ordered (V.sUnion F) x ∈ G →
    RestrictsTo V P F (firstFilter V G) ∧
    x ∈ OnSecond V Q (factor_first h) (secondFilter h) ∧
    SmallGeneric V U Q L u (OnSecond V Q (factor_first h) (secondFilter h))

theorem lift_pair (o : CandidateOps V U) (c : CoveredCut V U)
    (r : FirstTrace.Roster V U X P) (w : Portion V U W.Q Q)
    (q : V.mem Q U) (v : ValidStems W S) (s : V.mem S U)
    (j : Count V U) (hp : V.mem p P) (hx : V.mem x Q) (d : Covers V p x) :
    ∃ F f R u L, LiftPair W U X P Q S p x F f R u L := by
  obtain ⟨_,_,_,_,_,g,z,e,m⟩ := every_name o r w q v s j hp
  have b := (triple_simple (A := W)).mpr ⟨r.ok hp,((w _).mp hx).2,d⟩
  have l := lower_hand b g.refines
  refine ⟨_,_,_,_,_,g,z,e,⟨l,b,(step_simple _ _ _ _ _).mpr ⟨g.refines.2.2,
    ((step_simple _ _ _ _ _).mp ((tripleOrder W).refl _ l)).2⟩⟩,m,?_⟩
  intro G h a
  have y := (joint_iff (factor_first h) (Y := secondFilter h) l).mp (by rw [factor_eq]; exact a)
  exact ⟨g.trace (factor_first h) y.1,⟨hx,y.2⟩,
    induced_filter o c r w q v s g e z (factor_first h) y.1 (factor_second h) hx y.2⟩

end IU13B2.Dyadic.InternalTree.Loom
