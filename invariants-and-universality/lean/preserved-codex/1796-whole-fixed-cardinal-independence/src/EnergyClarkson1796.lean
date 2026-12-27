import EnergyBounds1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {o : Curve s} {W B : M.obj}
variable {a b c d : MagnitudeCut s} {x y z w : Vec s W}

theorem Vec.sum_scaled (a b c d : MagnitudeCut s)
    (h : ∀ i hi, a*x.get i hi + b*y.get i hi ≤ c*z.get i hi + d*w.get i hi) :
    a*x.sum + b*y.sum ≤ c*z.sum + d*w.sum := by
  obtain ⟨A,p⟩ := x.stretch a
  obtain ⟨D,q⟩ := y.stretch b
  obtain ⟨E,r⟩ := z.stretch c
  obtain ⟨F,t⟩ := w.stretch d
  rw [← Vec.sum_scale _ p,← Vec.sum_scale _ q,← Vec.sum_scale _ r,← Vec.sum_scale _ t]
  exact Vec.sum_compare fun i hi => by rw [p _ hi,q _ hi,r _ hi,t _ hi]; exact h i hi

theorem double_positive (s : ScalarSystem M) : (1 : MagnitudeCut s)+1 ≠ 0 :=
  val_notzero (val_left _ _) (val_nonzero s)

theorem energy_clarkson (p : Energy o B z c) (q : Energy o B w d)
    (e : Bound o B x a) (f : Bound o B y b)
    (law : ∀ i hi,
      (1+1)*(z.get i hi*z.get i hi + w.get i hi*w.get i hi) ≤
        x.get i hi*x.get i hi + y.get i hi*y.get i hi) :
    (1+1)*(c+d) ≤ a+b := by
  let two : MagnitudeCut s := 1+1
  obtain ⟨t,k⟩ := val_inverse (double_positive s)
  have l : c+d ≤ t*(a+b) := by
    apply p.pair q
    intro u v r j i h
    obtain ⟨g,m,n⟩ := price_max i h
    obtain ⟨A,hA,a1⟩ := score_read z u
    obtain ⟨D,hD,a2⟩ := score_read w r
    obtain ⟨E,hE,a3⟩ := score_read x g
    obtain ⟨F,hF,a4⟩ := score_read y g
    have z1 : two*A.sum + two*D.sum ≤ 1*E.sum + 1*F.sum := by
      apply Vec.sum_scaled
      intro j hj
      rw [a1 _ hj,a2 _ hj,a3 _ hj,a4 _ hj,MagnitudeCut.one_mul,MagnitudeCut.one_mul]
      have v := n j hj
      have low := val_mul two (val_add
        (val_right (z.get j hj*z.get j hj) v.1)
        (val_right (w.get j hj*w.get j hj) v.2))
      have hi := val_mul (g.get _ hj) (law _ hj)
      rw [Lean.Grind.Semiring.left_distrib two,← Lean.Grind.Semiring.left_distrib (g.get _ hj),
        ← MagnitudeCut.mul_assoc two (g.get _ hj),MagnitudeCut.mul_comm two (g.get _ hj),
        MagnitudeCut.mul_assoc (g.get _ hj) two] at low
      rw [Lean.Grind.Semiring.left_distrib (g.get j hj) (x.get j hj*x.get j hj)] at hi
      exact val_trans low hi
    rw [hA,hD,hE,hF,MagnitudeCut.one_mul,MagnitudeCut.one_mul,
      ← Lean.Grind.Semiring.left_distrib] at z1
    have z2 := val_mul t (val_trans z1 (val_add (e _ _ m) (f _ _ m)))
    have rel : (v+j+a)+(v+j+b) = two*(v+j)+(a+b) := by unfold two; grind
    change t*two = 1 at k
    rw [← MagnitudeCut.mul_assoc,k,MagnitudeCut.one_mul,rel,
      Lean.Grind.Semiring.left_distrib,← MagnitudeCut.mul_assoc,k,MagnitudeCut.one_mul] at z2
    exact z2
  have v := val_mul two l
  change t*two = 1 at k
  rw [← MagnitudeCut.mul_assoc,MagnitudeCut.mul_comm two t,k,MagnitudeCut.one_mul] at v
  exact v

end IU1796.Lower
