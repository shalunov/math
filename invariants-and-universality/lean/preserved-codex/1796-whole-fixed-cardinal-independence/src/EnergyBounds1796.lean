import PriceMax1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {o : Curve s} {W B : M.obj}
variable {a b c d : MagnitudeCut s} {x y z : Vec s W}

def Bound (o : Curve s) (B : M.obj) (x : Vec s W) (a : MagnitudeCut s) :=
  ∀ w : Vec s W, ∀ c, Price o B w c → score x w ≤ c + a

def Energy (o : Curve s) (B : M.obj) (x : Vec s W) (a : MagnitudeCut s) :=
  Bound o B x a ∧ ∀ b, Bound o B x b → a ≤ b

theorem zero_price (o : Curve s) (B W : M.obj) :
    ∃ w : Vec s W, Price o B w 0 ∧ ∀ x, score x w = 0 := by
  obtain ⟨w,h⟩ := vec_zero s W
  have k (x : Vec s W) : score x w = 0 := by
    obtain ⟨q,t,z⟩ := score_read x w
    rw [← t]
    exact q.sum_zero (fun _ hi => by rw [z _ hi,h _ hi,Lean.Grind.Semiring.zero_mul])
  exact ⟨w,fun x _ => by rw [k]; exact val_zero _,k⟩

theorem Bound.scale (h : Bound o B x a) (d : MagnitudeCut s)
    (e : ∀ i hi, y.get i hi = d * x.get i hi) : Bound o B y (o.atCut d * a) := by
  intro w c p
  rw [score_scale w e]
  by_cases hd : d = 0
  · rw [hd,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.zero_mul]
    exact val_zero _
  obtain ⟨t,dt⟩ := val_inverse (o.positive hd)
  obtain ⟨u,g⟩ := w.stretch (t*(d*d))
  have k := val_mul (o.atCut d) (h _ _ (price_scale p g dt))
  rw [score_cost _ g,MagnitudeCut.mul_assoc t (d*d),Lean.Grind.Semiring.left_distrib (o.atCut d),
    ← MagnitudeCut.mul_assoc (o.atCut d) t,← MagnitudeCut.mul_assoc (o.atCut d) t,
    MagnitudeCut.mul_comm (o.atCut d) t,dt,MagnitudeCut.one_mul,MagnitudeCut.one_mul] at k
  exact k

theorem Energy.scale (h : Energy o B x a) (d : MagnitudeCut s)
    (e : ∀ i hi, y.get i hi = d * x.get i hi) : Energy o B y (o.atCut d * a) := by
  refine ⟨h.1.scale d e,?_⟩
  intro v hv
  by_cases hd : d = 0
  · rw [hd,o.zero,Lean.Grind.Semiring.zero_mul]
    exact val_zero _
  obtain ⟨t,dt⟩ := val_inverse hd
  have k := val_mul (o.atCut d) (h.2 _ (hv.scale (y := x) t (fun _ hi => by
    rw [e _ hi,← MagnitudeCut.mul_assoc,dt,MagnitudeCut.one_mul])))
  rw [← MagnitudeCut.mul_assoc,← o.mul,MagnitudeCut.mul_comm d,dt,o.one,MagnitudeCut.one_mul] at k
  exact k

theorem Energy.account (h : Energy o B x a)
    (w : ∀ v p, Price o B v p → b + score x v ≤ p + c) : b + a ≤ c := by
  obtain ⟨v,j,q⟩ := zero_price o B W
  have p := w _ _ j
  rw [q,Lean.Grind.Semiring.add_zero,Lean.Grind.Semiring.add_comm (0 : MagnitudeCut s),
    Lean.Grind.Semiring.add_zero] at p
  obtain ⟨t,rfl⟩ := val_diff p
  apply val_add (val_refl _)
  apply h.2
  intro u k g
  have j := w _ _ g
  rw [show k+(b+t) = b+(k+t) by grind] at j
  exact val_cancel_add _ j

theorem Energy.pair (g : Energy o B x a) (h : Energy o B y b)
    (q : ∀ u p v r, Price o B u p → Price o B v r →
      score x u + score y v ≤ (p+r)+c) : a+b ≤ c := by
  rw [Lean.Grind.Semiring.add_comm a]
  apply g.account
  intro u p i
  rw [Lean.Grind.Semiring.add_comm b]
  apply h.account
  intro v r j
  have t := q _ _ _ _ i j
  rw [show p+r+c = r+(p+c) by grind] at t
  exact t

theorem Energy.unique (u : Energy o B x a) (v : Energy o B x b) : a = b :=
  val_unique (u.2 _ v.1) (v.2 _ u.1)

end IU1796.Lower
