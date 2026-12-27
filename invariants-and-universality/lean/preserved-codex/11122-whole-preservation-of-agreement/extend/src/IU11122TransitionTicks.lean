import IU11122CutNeighbors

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

def Stair (A B D : N V) (q p : V.obj) :=
  ∃ i j k : N V, 0 < j ∧ i+k=j ∧ Rise V q (frac i j) ∧
    ∃ u v, p=V.ordered u v ∧ Tick (A*j+i) (B*j) (D*j) u ∧ Tick (A*j+k) (B*j) (D*j) v

def RawStair (V : ZFCModel.{0}) (a b d q p : V.obj) :=
  ∃ i j k r x y t m n u v,
    V.mem i V.omega ∧ V.mem j V.omega ∧ V.mem k V.omega ∧ j ≠ V.empty ∧
    NatAdd V.toSets i k j ∧ r=V.ordered i j ∧ Rise V q r ∧
    NatMul V.toSets a j x ∧ NatMul V.toSets b j y ∧ NatMul V.toSets d j t ∧
    NatAdd V.toSets x i m ∧ NatAdd V.toSets x k n ∧
    p=V.ordered u v ∧ RawTick V m y t u ∧ RawTick V n y t v

theorem dRawStair (V : ZFCModel.{0}) (a b d q p : Nat) :
    V.D (fun z => RawStair V (z a) (z b) (z d) (z q) (z p)) := by
  unfold RawStair
  repeat' first | apply dRawTick | apply dRise | apply codeNatMul | apply codeNatAdd | apply D.orderedEq | apply D.both | apply D.some | apply D.neg | apply lifteq | apply liftatom | apply tIndex | apply tOmega | apply tEmpty

theorem stair_raw : RawStair V A.val B.val D.val q p ↔ Stair A B D q p := by
  constructor
  · rintro ⟨i,j,k,r,x,y,t,m,n,u,v,mi,mj,mk,hj,ad,rfl,rise,mx,my,mt,am,an,hp,h,k'⟩
    let I : N V := ⟨i,mi⟩
    let J : N V := ⟨j,mj⟩
    let K : N V := ⟨k,mk⟩
    obtain rfl := (mul_iff (A:=A) (B:=J)).mp mx
    obtain rfl := (mul_iff (A:=B) (B:=J)).mp my
    obtain rfl := (mul_iff (A:=D) (B:=J)).mp mt
    obtain rfl := (add_iff (A:=A*J) (B:=I)).mp am
    obtain rfl := (add_iff (A:=A*J) (B:=K)).mp an
    exact ⟨I,J,K,N.pos.mpr hj,N.ext ((add_iff (A:=I) (B:=K)).mp ad).symm,rise,
      u,v,hp,raw_tick_iff.mp h,raw_tick_iff.mp k'⟩
  rintro ⟨i,j,k,hj,ad,rise,u,v,hp,h,k'⟩
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,i.num,j.num,k.num,N.pos.mp hj,add_iff.mpr (congrArg N.val ad.symm),
    rfl,rise,mul_iff.mpr (rfl : (A*j).val = _),mul_iff.mpr (rfl : (B*j).val = _),
    mul_iff.mpr (rfl : (D*j).val = _),add_iff.mpr rfl,add_iff.mpr rfl,hp,
    raw_tick_iff.mpr h,raw_tick_iff.mpr k'⟩

theorem stair_band (hd : 0 < D) (hj : 0 < J₀) (hi : 0 < I₀) (lt : I₀ < J₀)
    (a : Tick A B D l) (b : Tick (A+1) B D r)
    (t : Tick (A*J₀+I₀) (B*J₀) (D*J₀) z) : LessQ V l z ∧ LessQ V z r := by
  rw [tick_lt hd (times_pos hd hj) a t,tick_lt (times_pos hd hj) hd t b]
  constructor
  · convert plus_incr (A*(D*J₀)+B*J₀*D) (times_pos hi hd) using 1
    ring
  convert plus_strict (times_lt lt hd) (A*J₀*D+B*(D*J₀)) using 1 <;> ring

theorem stair_order (hd : 0 < D) (hj : 0 < J₀) (hk : 0 < K₀)
    (u : Tick (A*J₀+I₀) (B*J₀) (D*J₀) x)
    (v : Tick (A*K₀+H₀) (B*K₀) (D*K₀) y)
    (lt : I₀*K₀ < H₀*J₀) : LessQ V x y := by
  apply (tick_lt (times_pos hd hj) (times_pos hd hk) u v).mpr
  convert plus_strict (times_lt lt hd) (A*J₀*(D*K₀)+B*K₀*(D*J₀)) using 1 <;> ring

end
end IU11122
