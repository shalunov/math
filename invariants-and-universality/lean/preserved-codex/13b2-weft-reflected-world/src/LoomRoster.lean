import LoomUnpack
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

def Codec (V : ZFCModel.{0}) (U X Q π b d g : V.obj) :=
  V.mem π U ∧ V.mem b U ∧ V.mem g U ∧ Book V Q π b ∧ V.Map b Q X ∧
  Decoder V Q π b d ∧ Restricted V Q X d g

theorem codec (o : LocalOps V U) (c : CodeCuts V U) (k : ReplaceRows V U)
    (r : FirstTrace.Roster V U X P) (w : Portion V U W.Q Q)
    (q : V.mem Q U) (v : ValidStems W S) (s : V.mem S U) :
    ∃ π b d g, Codec V U X Q π b d g := by
  obtain ⟨π,b,i,j,h,m⟩ := local_book o.1.1.toOperations o.2.1 c r w q v s
  obtain ⟨d,y⟩ := decoder_exists V Q π b
  obtain ⟨g,t,l⟩ := local_decoder k r q i j m y
  exact ⟨_,_,_,_,i,j,t,h,m,y,l⟩

def OldList (V : ZFCModel.{0}) (U X B π b d g : V.obj) :=
  ∃ R x, V.mem R U ∧ V.mem x X ∧ StemCode.Roster V B R ∧ Written V π b R x ∧
    V.app g x = R ∧ V.app d x = R ∧ V.atPair g x R ∧
    (∀ q, V.mem q B ↔ ∃ i, V.mem i V.omega ∧ V.atPair R i q) ∧
    ∀ {G}, ∀ h : Generic (first V) G,
      (Ext h).app ((emb h).j d) ((emb h).j x) = (emb h).j R ∧
      (Ext h).app ((emb h).j g) ((emb h).j x) = (emb h).j R

theorem old_list (c : CodeCuts V U) (r : FirstTrace.Roster V U X P)
    (h : Codec V U X Q π b d g) (l : V.sub B Q) (p : PacketData W U X P Q S F B) :
    OldList V U X B π b d g := by
  obtain ⟨R,y,m⟩ := p.2.1
  obtain ⟨i,j,_,t,_,a,z⟩ := h
  obtain ⟨x,s,w,e,_⟩ := written_here c r i j t y m l a
  have eq := (z.2 x s).trans e
  obtain ⟨_,_,n⟩ := z.1
  refine ⟨R,x,y,s,m,w,eq,e,eq ▸ (n.2 _ s).2,m.range_eq,?_⟩
  intro G h
  exact ⟨(decode_absolute h a ((r.points _).mp s).2).trans (congrArg _ e),
    (lift_app (emb h) n s).trans (congrArg _ eq)⟩

def Closure (V : ZFCModel.{0}) (U : V.obj) :=
  CandidateOps V U ∧ CoveredCut V U ∧ CodeCuts V U ∧ ReplaceRows V U

theorem regular_closure (h : Universe V k d H) (ω : V.mem V.omega H) : Closure V H :=
  ⟨regular_candidate h ω,regular_covered h,regular_codes h ω,regular_rows h⟩

theorem coded_lift (o : Closure V U) (r : FirstTrace.Roster V U X P) (w : Portion V U W.Q Q)
    (q : V.mem Q U) (v : ValidStems W S) (s : V.mem S U) (j : Count V U) :
    ∃ π b d g, Codec V U X Q π b d g ∧
    ∀ p x, V.mem p P → V.mem x Q → Covers V p x →
      ∃ F f R u L, LiftPair W U X P Q S p x F f R u L ∧
        ∀ N, V.mem N U → Maximal V Q L (V.app u N) → OldList V U X (V.app u N) π b d g := by
  obtain ⟨y,l,c,k⟩ := o
  obtain ⟨_,_,_,_,t⟩ := codec y.1 c k r w q v s
  refine ⟨_,_,_,_,t,?_⟩
  intro p x e i z
  obtain ⟨_,_,_,_,_,h⟩ := lift_pair y l r w q v s j e i z
  exact ⟨_,_,_,_,_,h,fun _ n m => old_list c r t m.1 (h.2.2.2.2.1 _ n m)⟩

end IU13B2.Dyadic.InternalTree.Loom
