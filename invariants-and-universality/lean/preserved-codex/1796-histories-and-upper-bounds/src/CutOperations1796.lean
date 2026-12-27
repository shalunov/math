import FractionProduct1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R P T x y z : M.obj}

def FracOp (M : ZFCModel.{0}) (T : M.obj) (op : Radius M → Radius M → Radius M → Prop) :=
  ∀ a b c, M.atPair T (M.ordered (frac a) (frac b)) (frac c) ↔ op a b c

theorem frac_ops (q : Fractions M Q) :
    (∃ T, FracOp M T Radius.sum) ∧ (∃ T, FracOp M T Times) := by
  obtain ⟨A,p⟩ := M.cartesian Q Q
  obtain ⟨S,s⟩ := M.relate A Q (push M.empty (M.env M.one))
    (fun u => ∃ x y, u 0 = M.ordered x y ∧ AddTest M (u 2) (u 3) x y (u 1))
    (by repeat first | apply dAddTest | apply D.orderedEq | apply D.some | apply D.both)
  obtain ⟨T,t⟩ := M.relate A Q (M.env Q)
    (fun u => ∃ x y, u 0 = M.ordered x y ∧ TimesCode M x y (u 1))
    (by
      unfold TimesCode
      repeat first | apply D.product | apply D.equi | apply D.orderedEq | apply D.some | apply D.both)
  constructor
  · refine ⟨S,fun a b c => (s.2 _ _ (prod_hit p (q.has a) (q.has b)) (q.has c)).trans ?_⟩
    constructor
    · rintro ⟨x,y,e,h⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj e
      exact addTest_iff.mp h
    · exact fun h => ⟨_,_,rfl,addTest_iff.mpr h⟩
  · refine ⟨T,fun a b c => (t.2 _ _ (prod_hit p (q.has a) (q.has b)) (q.has c)).trans ?_⟩
    constructor
    · rintro ⟨x,y,e,h⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj e
      exact times_iff.mp h
    · exact fun h => ⟨_,_,rfl,times_iff.mpr h⟩

def OpenImage (M : ZFCModel.{0}) (Q T x y w : M.obj) :=
  ∃ a b c d, M.mem a x ∧ M.mem b y ∧ d = M.ordered a b ∧
    M.mem c Q ∧ M.atPair T d c ∧ Ground.Below M c w ∧ ¬Ground.Below M w c

def RealOp (M : ZFCModel.{0}) (Q R f : M.obj)
    (op : Radius M → Radius M → Radius M → Prop) :=
  Fractions M Q ∧ (∃ P, M.Product R R P ∧ M.Map f P R) ∧
  ∀ x y, M.mem x R → M.mem y R → ∀ w : Radius M,
    M.mem (frac w) (M.app f (M.ordered x y)) ↔
      ∃ a b c, M.mem (frac a) x ∧ M.mem (frac b) y ∧ op a b c ∧ Strict c w

theorem dImage (M : ZFCModel.{0}) (q t x y w : Nat) :
    M.D (fun s => OpenImage M (s q) (s t) (s x) (s y) (s w)) := by
  unfold OpenImage
  repeat first | apply dBelow | apply D.orderedEq | apply D.atPair | apply D.atom |
    apply D.neg | apply D.some | apply D.both

variable {op : Radius M → Radius M → Radius M → Prop}

theorem open_image_iff (q : Fractions M Q) (u : UpperCut M Q x) (v : UpperCut M Q y)
    (t : FracOp M T op) (w : Radius M) :
    OpenImage M Q T x y (frac w) ↔
      ∃ a b c, M.mem (frac a) x ∧ M.mem (frac b) y ∧ op a b c ∧ Strict c w := by
  constructor
  · rintro ⟨a,b,c,_,ha,hb,rfl,hc,k,l,n⟩
    obtain ⟨i,rfl⟩ := (q _).mp (u.sub _ ha)
    obtain ⟨j,rfl⟩ := (q _).mp (v.sub _ hb)
    obtain ⟨r,rfl⟩ := (q _).mp hc
    exact ⟨i,j,r,ha,hb,(t _ _ _).mp k,below_iff.mp l,fun e => n (below_iff.mpr e)⟩
  · rintro ⟨a,b,c,ha,hb,k,l,n⟩
    exact ⟨_,_,_,_,ha,hb,rfl,q.has c,(t _ _ _).mpr k,below_iff.mpr l,fun e => n (below_iff.mp e)⟩

end IU1796.History
