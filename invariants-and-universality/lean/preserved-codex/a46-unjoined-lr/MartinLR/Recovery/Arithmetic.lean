import MartinLR.Recovery
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l D L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

theorem mul_assoc (x y z : N M) :
    x *ₙ y *ₙ z = x *ₙ (y *ₙ z) := by
  apply D.ind (r:=fun j => x *ₙ y *ₙ j = x *ₙ (y *ₙ j)) _ _ _ z
  · let u := Num.norm (V.root M)
    exact (timesD (Num.const _) u).eq (timesD (Num.const _) (timesD (Num.const _) u))
  · rw [times_zero,times_zero,times_zero]
  intro i h
  rw [times_s,times_s,times_add,h]

scoped instance : Std.Associative (plus (M:=M)) := ⟨add_assoc⟩
scoped instance : Std.Commutative (plus (M:=M)) := ⟨comm⟩
scoped instance : Std.Associative (times (M:=M)) := ⟨mul_assoc⟩
scoped instance : Std.Commutative (times (M:=M)) := ⟨times_comm⟩

theorem fill (e : X ≤ Y) : X +ₙ (IU823FO.cut Y X) = Y := by
  obtain ⟨t,rfl⟩ := apart e
  rw [Exit.cut_plus]

theorem on_right (p : N M) (h : X ≤ Y) : p *ₙ X ≤ p *ₙ Y := by
  obtain ⟨t,rfl⟩ := apart h
  rw [times_add]
  exact leP ..

theorem on_left (p : N M) (h : X ≤ Y) : X *ₙ p ≤ Y *ₙ p := by
  rw [times_comm X,times_comm Y]
  exact on_right _ h

theorem product (a : X ≤ Y) (b : L ≤ R) : X *ₙ L ≤ Y *ₙ R :=
  ll (on_left _ a) (on_right _ b)

theorem prod_strict (a : 0 < p) (b : X < Y) : p *ₙ X < p *ₙ Y := by
  have e := on_right p (Sle.mpr b)
  rw [times_s] at e
  exact tll (by simpa only [p0] using strictR (p *ₙ X) a) e

theorem prod_pos (a : 0 < p) (b : 0 < X) : 0 < p *ₙ X := by
  simpa only [times_zero] using prod_strict a b

theorem prod_cancel (a : 0 < p) (e : p *ₙ X ≤ p *ₙ Y) : X ≤ Y :=
  (total _ _).resolve_right fun h => nlt e (prod_strict a h)

theorem prod_cancel_lt (e : p *ₙ X < p *ₙ Y) : X < Y :=
  (total _ _).resolve_left fun h => nlt (on_right p h) e

theorem prod_pc {o : Fn M} (u : Computes o a) (v : Computes o f) :
    Computes o (fun i => a i *ₙ f i) :=
  Computes.loop (s:=fun i _ r => r +ₙ a i) v (kon 0)
    (ident.right.right.add (u.ap ident.left))

theorem sum_cancel_right (e : X +ₙ p ≤ Y +ₙ p) : X ≤ Y := by
  rw [comm X p,comm Y p] at e
  exact drop_add e

theorem mul_drop {z : N M} (h : X +ₙ Y = L +ₙ R) (u : R ≤ z) :
    X ≤ L +ₙ z := ll (leP X Y) (by rw [h];exact monoR L u)

theorem twice (p : N M) : ev p = p +ₙ p := rfl

def cube (p : N M) := p *ₙ p *ₙ p
def sixfold (n : N M) := ev (ev n) +ₙ ev n
def eightfold (n : N M) := ev (ev (ev n))
def tenfold (n : N M) := eightfold n +ₙ ev n
def step (p : N M) := eightfold (cube p)

theorem six_add (n : N M) : sixfold n +ₙ ev n = eightfold n := by
  unfold sixfold eightfold ev
  ac_rfl

theorem step_positive (h : 0 < p) : 0 < step p := by
  have a : 0 < cube p := prod_pos (prod_pos h h) h
  exact tll (tll (tll a (leP _ _)) (leP _ _)) (leP _ _)

theorem full (p : N M) : step p = sixfold (cube p) +ₙ ev (cube p) :=
  (six_add _).symm

theorem even_prod (p q : N M) : ev p *ₙ q = ev (p *ₙ q) := add_times p p q

theorem even_times (p q : N M) : p *ₙ ev q = ev (p *ₙ q) := times_add p q q
end Triangle
end MartinLR.Recovery
