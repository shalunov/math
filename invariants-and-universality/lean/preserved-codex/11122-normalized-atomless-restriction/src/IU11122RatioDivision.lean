import IU11122ResidualMeasure

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
open IU11121.Forcing (Intersection intersection cap_event)
noncomputable section
variable {V : ZFCModel.{0}} {S c η T F B R g f h u v w x y z p q r s t a b m : V.obj}
variable {A D E J K L M H I P Q : N V}

/-- Product of two internal ratio representatives, without reducing
either fraction or identifying different codes. -/
def RatioProduct (V : ZFCModel.{0}) (r s t : V.obj) :=
  ∃ a b d e i j, Ratio V.toSets r a b ∧ Ratio V.toSets s d e ∧
    NatMul V.toSets a d i ∧ NatMul V.toSets b e j ∧ t = V.ordered i j

theorem dRatioProduct (V : ZFCModel.{0}) (r s t : Nat) :
    V.D (fun z => RatioProduct V (z r) (z s) (z t)) := by
  unfold RatioProduct Ratio
  cellCode V <;> exact 0

theorem ratio_product_iff (hd : 0 < D) (hj : 0 < J) :
    RatioProduct V (frac A D) (frac E J) t ↔ t = frac (A*E) (D*J) := by
  constructor
  · rintro ⟨a,b,d,e,i,j,r,s,h,k,eq⟩
    obtain ⟨rfl,rfl⟩ := decompose r
    obtain ⟨rfl,rfl⟩ := decompose s
    obtain rfl := (mul_iff (A := A) (B := E)).mp h
    obtain rfl := (mul_iff (A := D) (B := J)).mp k
    exact eq
  rintro rfl
  exact ⟨_,_,_,_,_,_,ratio A hd,ratio E hj,mul_iff.mpr rfl,mul_iff.mpr rfl,rfl⟩

/-- The positive rational r lies below x/m if multiplying it by
some positive rational outside m gives a member of x. -/
def DivideTest (V : ZFCModel.{0}) (m x r : V.obj) :=
  PosRat V.toSets r ∧ ∃ s t, PosRat V.toSets s ∧ ¬ V.mem s m ∧
    RatioProduct V r s t ∧ V.mem t x

def CutDivision (V : ZFCModel.{0}) (m x u : V.obj) :=
  ∀ r, V.mem r u ↔ DivideTest V m x r

theorem dDivideTest (V : ZFCModel.{0}) (m x r : Nat) :
    V.D (fun z => DivideTest V (z m) (z x) (z r)) := by
  unfold DivideTest
  repeat' first | apply dRat | apply dRatioProduct | apply D.atom | apply D.neg |
    apply D.both | apply D.some

theorem dCutDivision (V : ZFCModel.{0}) (m x u : Nat) :
    V.D (fun z => CutDivision V (z m) (z x) (z u)) :=
  D.every ((D.atom V 0 (u+1)).iff (dDivideTest V (m+1) (x+1) 0))

theorem division_set (m x : V.obj) : ∃ u, CutDivision V m x u := by
  obtain ⟨P,hp⟩ := V.cartesian V.omega V.omega
  obtain ⟨u,h⟩ := V.cut P (push m (V.env x))
    (fun z => DivideTest V (z 1) (z 2) (z 0)) (dDivideTest V 1 2 0)
  refine ⟨u,fun r => (h r).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨⟨a,b,⟨ma,mb,_,eq⟩,_⟩,_⟩
  exact (hp r).mpr ⟨a,b,ma,mb,eq⟩

theorem division_frac (div : CutDivision V m x u) (ha : 0 < A) (hd : 0 < D) :
    V.mem (frac A D) u ↔ ∃ i j : N V, 0 < i ∧ 0 < j ∧ ¬ V.mem (frac i j) m ∧
      V.mem (frac (A*i) (D*j)) x := by
  rw [div _]
  constructor
  · rintro ⟨_,s,t,ps,no,prod,mem⟩
    obtain ⟨i,j,pi,pj,rfl⟩ := read_pos ps
    rw [(ratio_product_iff hd pj).mp prod] at mem
    exact ⟨_,_,pi,pj,no,mem⟩
  rintro ⟨i,j,pi,pj,no,mem⟩
  exact ⟨positive ha hd,_,_,positive pi pj,no,(ratio_product_iff hd pj).mpr rfl,mem⟩

/-- Explicit strict upper witness inside x, equivalent to the
membership test used to define the quotient graph. -/
theorem division_strict (cx : Cut V.toSets x) (div : CutDivision V m x u) (r : V.obj) :
    V.mem r u ↔ PosRat V.toSets r ∧ ∃ s t a, PosRat V.toSets s ∧ ¬ V.mem s m ∧
      RatioProduct V r s t ∧ V.mem a x ∧ RatLT V.toSets t a := by
  rw [div r]
  constructor
  · rintro ⟨pr,s,t,ps,no,prod,mem⟩
    obtain ⟨_,a,ma,lt⟩ := cx.2.1 t mem
    exact ⟨pr,s,t,a,ps,no,prod,ma,lt⟩
  rintro ⟨pr,s,t,a,ps,no,prod,ma,lt⟩
  refine ⟨pr,s,t,ps,no,prod,cx.2.2 _ _ ?_ ma lt⟩
  obtain ⟨i,j,pi,pj,rfl⟩ := read_pos pr
  obtain ⟨k,l,pk,pl,rfl⟩ := read_pos ps
  rw [(ratio_product_iff pj pl).mp prod]
  exact positive (times_pos pi pk) (times_pos pj pl)

end
end IU11122
