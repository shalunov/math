import IU11122SignedEndpointNull

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}

/-- K/(BD) is r-l in the three possible ordered sign configurations.
Here A/B and C/D are the unsigned magnitudes. -/
def SpanBranch (l r : V.obj) (A B C D K : N V) :=
  (l = plusQ A B ∧ r = plusQ C D ∧ A*D+K=C*B) ∨
  (l = minusQ A B ∧ r = minusQ C D ∧ C*B+K=A*D) ∨
  (l = minusQ A B ∧ r = plusQ C D ∧ K=A*D+C*B)

def Span (V : ZFCModel.{0}) (l r w : V.obj) :=
  ∃ A B C D K : N V, 0 < B ∧ 0 < D ∧ SpanBranch l r A B C D K ∧ Weight K (B*D) w

def RawSpan (V : ZFCModel.{0}) (l r w : V.obj) :=
  ∃ a b c d p q i j k t, Ratio V.toSets p a b ∧ Ratio V.toSets q c d ∧
    V.mem k V.omega ∧ NatMul V.toSets a d i ∧ NatMul V.toSets c b j ∧
    NatMul V.toSets b d t ∧
    ((l = V.ordered V.empty p ∧ r = V.ordered V.empty q ∧ NatAdd V.toSets i k j) ∨
     (l = V.ordered V.one p ∧ r = V.ordered V.one q ∧ NatAdd V.toSets j k i) ∨
     (l = V.ordered V.one p ∧ r = V.ordered V.empty q ∧ NatAdd V.toSets i j k)) ∧
    ∀ u, V.mem u w ↔ Low V k t u

theorem dRawSpan (V : ZFCModel.{0}) (l r w : Nat) :
    V.D (fun z => RawSpan V (z l) (z r) (z w)) := by
  unfold RawSpan Ratio
  repeat' first | apply liftNatMul | apply liftNatAdd | apply dLow | apply D.atom | apply tIndex | apply tEmpty | apply tOmega | apply tOne | apply tOrdered | apply liftatom | apply lifteq | apply D.both | apply D.either | apply D.iff | apply D.neg | apply D.some | apply D.every
  all_goals exact 0

theorem rawSpan_iff : RawSpan V l r w ↔ Span V l r w := by
  constructor
  · rintro ⟨a,b,c,d,p,q,i,j,k,t,⟨ma,mb,hb,rfl⟩,⟨mc,md,hd,rfl⟩,mk,eqi,eqj,eqt,side,wt⟩
    let A : N V := ⟨a,ma⟩
    let B : N V := ⟨b,mb⟩
    let C : N V := ⟨c,mc⟩
    let D : N V := ⟨d,md⟩
    let K : N V := ⟨k,mk⟩
    obtain rfl := (mul_iff (A := A) (B := D)).mp eqi
    obtain rfl := (mul_iff (A := C) (B := B)).mp eqj
    obtain rfl := (mul_iff (A := B) (B := D)).mp eqt
    refine ⟨A,B,C,D,K,N.pos.mpr hb,N.pos.mpr hd,?_,wt⟩
    rcases side with ⟨x,y,h⟩|⟨x,y,h⟩|⟨x,y,h⟩
    · exact .inl ⟨x,y,N.ext ((add_iff (A := A*D) (B := K)).mp h).symm⟩
    · exact .inr (.inl ⟨x,y,N.ext ((add_iff (A := C*B) (B := K)).mp h).symm⟩)
    exact .inr (.inr ⟨x,y,N.ext ((add_iff (A := A*D) (B := C*B)).mp h)⟩)
  rintro ⟨a,b,c,d,k,hb,hd,side,wt⟩
  refine ⟨_,_,_,_,_,_,_,_,_,_,ratio a hb,ratio c hd,k.num,mul_iff.mpr rfl,
    mul_iff.mpr rfl,mul_iff.mpr rfl,?_,wt⟩
  rcases side with ⟨x,y,h⟩|⟨x,y,h⟩|⟨x,y,h⟩
  · exact .inl ⟨x,y,add_iff.mpr (congrArg N.val h.symm)⟩
  · exact .inr (.inl ⟨x,y,add_iff.mpr (congrArg N.val h.symm)⟩)
  exact .inr (.inr ⟨x,y,add_iff.mpr (congrArg N.val h)⟩)

theorem dSpan (V : ZFCModel.{0}) (l r w : Nat) :
    V.D (fun z => Span V (z l) (z r) (z w)) :=
  (dRawSpan V l r w).congr fun _ => rawSpan_iff

theorem span_exists (h : LessQ V l r) : ∃ w, Span V l r w := by
  obtain ⟨⟨a,b,hb,hl⟩,⟨c,d,hd,hr⟩,lt⟩ := lessQ_iff.mp h
  suffices ∃ k, SpanBranch l r a b c d k by
    obtain ⟨k,hk⟩ := this
    obtain ⟨w,hw⟩ := low_set k (b*d)
    exact ⟨w,a,b,c,d,k,hb,hd,hk,hw⟩
  rcases hl with rfl|⟨_,rfl⟩ <;> rcases hr with rfl|⟨_,rfl⟩
  · obtain ⟨k,hk⟩ := gap ((lt_pp hb hd).mp lt).le
    exact ⟨k,.inl ⟨rfl,rfl,hk⟩⟩
  · exact (not_lt_pm _ _ _ _ lt).elim
  · exact ⟨_,.inr (.inr ⟨rfl,rfl,rfl⟩)⟩
  obtain ⟨k,hk⟩ := gap ((lt_mm hb hd).mp lt).le
  exact ⟨k,.inr (.inl ⟨rfl,rfl,hk⟩)⟩

end
end IU11122
