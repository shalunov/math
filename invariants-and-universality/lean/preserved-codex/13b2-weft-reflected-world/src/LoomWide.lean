import LoomBan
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
def PacketData (W : Stock V) (U X P Q S F B : V.obj) :=
  SmallIn V U B ∧ (∃ R, V.mem R U ∧ StemCode.Roster V B R) ∧
  (∃ a j T E Y L Z b, V.mem a F ∧ V.mem a P ∧ Fixed V a B ∧
    V.mem j U ∧ Index V a j ∧ PathTransfer W U X Q S a j B T E Y L ∧
    V.mem Z U ∧ V.mem b U ∧ Rank V Y L Z b ∧ ¬ Cross.Failure W a B ∧ Predense W B a) ∧
  Predense W B (V.sUnion F)

theorem wide (o : LocalOps V U) (y : RejectCut V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (q : V.mem Q U) (v : ValidStems W S) (s : V.mem S U)
    (g : FirstMaster V U X P p F f (V.sUnion F)) (e : Edges V X Q (V.sUnion F) L)
    (m : Maximal V Q L B) (i : SmallIn V U B)
    (k : ∃ R, V.mem R U ∧ StemCode.Roster V B R) (b : V.mem a F) (d : Fixed V a B) :
    PacketData W U X P Q S F B := by
  obtain ⟨c,h,x,l⟩ := clear o.1.1.toBasis r w g e i.1 m y q b d
  obtain ⟨j,T,E,Y,A,z,n,t,iff₀,pd⟩ :=
    same_candidate o.1.1 r v s w (g.filter.sub _ h) i.1 m.1
  obtain ⟨Z,rank,u,j₀,rx⟩ := t.certificate.mp l
  exact ⟨i,k,⟨_,_,_,_,_,_,_,_,h,g.filter.sub _ h,fixed_up d x,z,n,t,u,j₀,rx,mt iff₀.mp l,pd l⟩,
    fun z m => pd l z (z.weaker _ m _ (g.extendsFilter _ h))⟩

def CandidateOps (V : ZFCModel.{0}) (U : V.obj) := LocalOps V U ∧ RejectCut V U

theorem regular_candidate (h : Universe V k d H) (ω : V.mem V.omega H) : CandidateOps V H :=
  ⟨regular_local h ω,regular_reject h⟩

/-- The table precedes the generic. Both antichain maximality and the
evaluation of the original name refer to the same small extension. -/
theorem wide_name (o : CandidateOps V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (q : V.mem Q U) (v : ValidStems W S) (s : V.mem S U)
    (n : V.mem N U) :
    ∃ M, V.mem M U ∧ ∀ p F f R u L, FirstMaster V U X P p F f (V.sUnion F) →
      Read.Evaluation V U F R u → Edges V X Q (V.sUnion F) L →
      Maximal V Q L (V.app u N) →
      ReadsTable V Q M F (V.app u N) ∧ PacketData W U X P Q S F (V.app u N) := by
  obtain ⟨M,h,t⟩ := named_register o.1 r w q v s n
  refine ⟨M,h,?_⟩
  intro p F f R u L g a e m
  obtain ⟨b,i,k,_,y,z,_⟩ := t _ _ _ _ g.filter a e m
  exact ⟨b,wide o.1 o.2 r w q v s g e m i k y z⟩

theorem every_name (o : CandidateOps V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (q : V.mem Q U) (v : ValidStems W S) (s : V.mem S U)
    (c : Count V U) (hp : V.mem p P) :
    ∃ F f R u L, FirstMaster V U X P p F f (V.sUnion F) ∧
      Read.Evaluation V U F R u ∧ Edges V X Q (V.sUnion F) L ∧
      ∀ N, V.mem N U → Maximal V Q L (V.app u N) →
        PacketData W U X P Q S F (V.app u N) := by
  obtain ⟨F,f,_,g⟩ := first_coordinate_master r c hp
  obtain ⟨R,u,a⟩ := Read.evaluate r.model.transitive F
  obtain ⟨L,e⟩ := edges V X Q (V.sUnion F)
  refine ⟨_,_,_,_,_,g,a,e,?_⟩
  intro N n m
  obtain ⟨_,_,z⟩ := wide_name o r w q v s n
  exact (z _ _ _ _ _ _ g a e m).2

end IU13B2.Dyadic.InternalTree.Loom
