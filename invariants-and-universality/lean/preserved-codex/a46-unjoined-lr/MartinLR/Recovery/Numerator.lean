import MartinLR.Recovery.Cells
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 275000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

theorem squareD {f : Γ → N M} (a : Num A f) :
    Num A (fun t => step (f t)) := by
  have h := timesD (timesD a a) a
  have j := h.add h
  have k := j.add j
  exact k.add k

theorem firstD {P U V W : Γ → N M}
    (p : Num A P) (a : Num A U) (b : Num A V) (w : Num A W) :
    Num A (fun t => first (P t) (U t) (V t) (W t)) := by
  have j := timesD w (p.cut w)
  exact (timesD (squareD p) w).add
    ((timesD j (timesD a p)).add (timesD (timesD j w) b))

theorem boxD {P U V W T : Γ → N M}
    (p : Num A P) (a : Num A U) (b : Num A V) (w : Num A W) (t : Num A T) :
    D A (fun z => Box (P z) (U z) (V z) (W z) (T z)) :=
  ((firstD p a b t).le (timesD (squareD p) w.s)).and
    ((timesD (squareD p) w).le (firstD p a.s b.s t.s))

theorem stepPC {o : Fn M} (p : Computes o a) :
    Computes o (fun i => step (a i)) := by
  have h := prod_pc (prod_pc p p) p
  have j := h.add h
  have k := j.add j
  exact k.add k

theorem firstPC {o P U V W : Fn M}
    (p : Computes o P) (a : Computes o U) (b : Computes o V) (w : Computes o W) :
    Computes o (fun t => first (P t) (U t) (V t) (W t)) := by
  have j := prod_pc w (p.cut w)
  exact (prod_pc (stepPC p) w).add
    ((prod_pc j (prod_pc a p)).add (prod_pc (prod_pc j w) b))

theorem boxPC {o P U V W T : Fn M}
    (p : Computes o P) (a : Computes o U) (b : Computes o V)
    (w : Computes o W) (t : Computes o T) :
    Check o (fun z => Box (P z) (U z) (V z) (W z) (T z)) :=
  (Check.le (firstPC p a b t) (prod_pc (stepPC p) w.succ)).both
    (Check.le (prod_pc (stepPC p) w) (firstPC p a.succ b.succ t.succ))

def sixteen (i : N M) := ev (ev (ev (ev i)))

theorem sum_double (a b : N M) : ev a +ₙ ev b = ev (a +ₙ b) := by unfold ev;ac_rfl

theorem double_cut (l : X ≤ p) :
    IU823FO.cut (ev p) (ev X) = ev (IU823FO.cut p X) := by
  obtain ⟨k,rfl⟩ := apart l
  rw [←sum_double,Exit.cut_plus,Exit.cut_plus]

theorem double_step (p X : N M) :
    step (ev p) *ₙ ev X = sixteen (step p *ₙ X) := by
  simp only [step,cube,eightfold,sixteen,even_prod,even_times]

theorem double_first (a b : N M) (l : X ≤ p) :
    first (ev p) (ev a) (ev b) (ev X) = sixteen (first p a b X) := by
  unfold first image
  rw [double_step]
  simp only [correction,gated,Option.getD,bump,double_cut l,
    sixteen,even_prod,even_times,sum_double]

theorem lift_order (a : sixteen X ≤ sixteen Y) : X ≤ Y := by
  have w (u v : N M) (b : ev u ≤ ev v) : u ≤ v :=
    (total _ _).resolve_right fun h => nlt b (tll (next _) (le_of_lt (evlt h)))
  exact w _ _ (w _ _ (w _ _ (w _ _ a)))

theorem child (x : Real M) (n : N M) : S (rank x (S n)) ≤ ev (S (rank x n)) := by
  have l := monoS (rank_interval x n).2
  rw [ev,ps,sp]
  exact l

def Cell (a b y x : Real M) (n : N M) :=
  Box (pow n) (rank a n) (rank b n) (rank y n) (rank x n)

def Move (a b y x : Real M) := ∀ n, Cell a b y x n

theorem cellD {a b y x : Γ → Real M} {j : Γ → N M}
    (u : RV A a) (v : RV A b) (w : RV A y) (t : RV A x) (l : Num A j) :
    D A (fun z => Cell (a z) (b z) (y z) (x z) (j z)) :=
  boxD (stretchD (Num.const 1) l) (rankD u l) (rankD v l) (rankD w l) (rankD t l)

theorem scale_first (a b x : Real M) (n : N M) :
    sixteen (first (pow n) (rank a n) (rank b n) (rank x n)) ≤
      first (pow (S n)) (rank a (S n)) (rank b (S n)) (rank x (S n)) := by
  have y (r : Real M) := (rank_interval r n).1
  have e := coeff_mono (pow (S n)) (ev (rank x n)) (y a) (y b)
  rw [show pow (S n) = ev (pow n) from stretch_s 1 n,
    double_first _ _ (le_of_lt (rank_bound x n))] at e
  rw [←show pow (S n) = ev (pow n) from stretch_s 1 n] at e
  exact ll e (first_mono (le_of_lt (rank_bound a _)) (le_of_lt (rank_bound b _)) (y x)
    (le_of_lt (rank_bound x _)))

theorem scale_upper (a b x : Real M) (n : N M) :
    first (pow (S n)) (S (rank a (S n))) (S (rank b (S n))) (S (rank x (S n))) ≤
      sixteen (first (pow n) (S (rank a n)) (S (rank b n)) (S (rank x n))) := by
  have h : ev (S (rank x n)) ≤ pow (S n) := by
    rw [show pow (S n) = ev (pow n) from stretch_s 1 n]
    exact sum_mono (Sle.mpr (rank_bound x n)) (Sle.mpr (rank_bound x n))
  apply ll (first_mono (Sle.mpr (rank_bound a _)) (Sle.mpr (rank_bound b _))
    (child x n) h)
  have e := coeff_mono (ev (pow n)) (ev (S (rank x n))) (child a n) (child b n)
  rw [double_first _ _ (Sle.mpr (rank_bound x n))] at e
  rw [show pow (S n) = ev (pow n) from stretch_s 1 n]
  exact e

theorem cell_parent {a : Real M} (e : Cell a b y x (S n)) : Cell a b y x n := by
  constructor
  · apply lift_order
    rw [←double_step,←show pow (S n) = ev (pow n) from stretch_s 1 n]
    exact ll (scale_first a b x n) (ll e.1 (on_right _ (child y n)))
  apply lift_order
  rw [←double_step,←show pow (S n) = ev (pow n) from stretch_s 1 n]
  exact ll (on_right _ (rank_interval y n).1) (ll e.2 (scale_upper a b x n))

theorem cell_ancestor {a : Real M} (l : k ≤ n) (e : Cell a b y x n) : Cell a b y x k := by
  obtain ⟨j,rfl⟩ := apart l
  apply D.ind (r:=fun i => Cell a b y x (plus k i) → Cell a b y x k) _ _ _ j e
  · let v := Num.norm (V.root M)
    exact (cellD (RV.const _) (RV.const _) (RV.const _) (RV.const _) ((Num.const _).add v)).imp
      (cellD (RV.const _) (RV.const _) (RV.const _) (RV.const _) (Num.const _))
  · rw [p0]
    exact id
  intro i h u
  rw [ps] at u
  exact h (cell_parent u)
end Triangle
end MartinLR.Recovery
