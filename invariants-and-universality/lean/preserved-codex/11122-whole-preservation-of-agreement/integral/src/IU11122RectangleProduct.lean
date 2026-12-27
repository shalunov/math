import IU11122LengthAgreementReduction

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
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

def RectTest (V : ZFCModel.{0}) (x y r : V.obj) :=
  PosRat V.toSets r ∧ ∃ p q t, V.mem p x ∧ V.mem q y ∧ RatioProduct V p q t ∧
    RatLT V.toSets r t

def RectProduct (V : ZFCModel.{0}) (x y z : V.obj) :=
  ∀ r, V.mem r z ↔ RectTest V x y r

theorem dRectTest (V : ZFCModel.{0}) (x y r : Nat) :
    V.D (fun s => RectTest V (s x) (s y) (s r)) := by
  unfold RectTest
  repeat' first | apply dRat | apply dLt | apply dRatioProduct | apply D.some | apply D.atom | apply D.both

theorem dRectProduct (V : ZFCModel.{0}) (x y z : Nat) :
    V.D (fun s => RectProduct V (s x) (s y) (s z)) := by
  unfold RectProduct
  repeat' first | apply dRectTest | apply D.every | apply D.iff | apply D.atom

theorem rect_set (x y : V.obj) : ∃ z, RectProduct V x y z := by
  obtain ⟨p,hp⟩ := V.cartesian V.omega V.omega
  obtain ⟨z,h⟩ := V.cut p (push x (V.env y)) (fun s => RectTest V (s 1) (s 2) (s 0))
    (dRectTest V 1 2 0)
  refine ⟨z,fun q => (h q).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨⟨a,b,⟨ha,hb,_,e⟩,_⟩,_⟩
  exact (hp _).mpr ⟨a,b,ha,hb,e⟩

theorem rect_flip_test (cx : Cut V.toSets x) (cy : Cut V.toSets y)
    (h : RectTest V x y r) : RectTest V y x r := by
  obtain ⟨pr,p,q,t,mp,mq,hp,lt⟩ := h
  obtain ⟨a,b,_,hb,rfl⟩ := read_pos (cx.2.1 _ mp).1
  obtain ⟨c,d,_,hd,rfl⟩ := read_pos (cy.2.1 _ mq).1
  obtain rfl := (ratio_product_iff hb hd).mp hp
  exact ⟨pr,_,_,_,mq,mp,(ratio_product_iff hd hb).mpr (by rw [mul_comm a,mul_comm b]),lt⟩

theorem rect_flip (cx : Cut V.toSets x) (cy : Cut V.toSets y)
    (h : RectProduct V x y z) : RectProduct V y x z :=
  fun _ => (h _).trans ⟨rect_flip_test cx cy,rect_flip_test cy cx⟩

theorem rect_fraction (cx : Cut V.toSets x) (cy : Cut V.toSets y)
    (h : RectProduct V x y z) (ha : 0 < A) (hd : 0 < D) :
    V.mem (frac A D) z ↔ ∃ i j : N V, 0 < i ∧ 0 < j ∧ V.mem (frac i j) x ∧
      V.mem (frac (A*j) (D*i)) y := by
  constructor
  · intro hit
    obtain ⟨_,p,q,t,mp,mq,hp,lt⟩ := (h _).mp hit
    obtain ⟨i,j,hi,hj,rfl⟩ := read_pos (cx.2.1 _ mp).1
    obtain ⟨k,l,_,hl,rfl⟩ := read_pos (cy.2.1 _ mq).1
    obtain rfl := (ratio_product_iff hj hl).mp hp
    refine ⟨i,j,hi,hj,mp,cy.2.2 _ _ (positive (times_pos ha hj) (times_pos hd hi)) mq
      ((frac_lt (times_pos hd hi) hl).mpr ?_)⟩
    rw [mul_assoc,show k*(D*i)=i*k*D by ring]
    exact (frac_lt hd (times_pos hj hl)).mp lt
  rintro ⟨i,j,hi,hj,mp,mq⟩
  obtain ⟨_,q,mq',lt⟩ := cy.2.1 _ mq
  obtain ⟨k,l,_,hl,rfl⟩ := read_pos (cy.2.1 _ mq').1
  refine (h _).mpr ⟨positive ha hd,_,_,_,mp,mq',(ratio_product_iff hj hl).mpr rfl,
    (frac_lt hd (times_pos hj hl)).mpr ?_⟩
  rw [← mul_assoc,show i*k*D=k*(D*i) by ring]
  exact (frac_lt (times_pos hd hi) hl).mp lt

end
end IU11122
