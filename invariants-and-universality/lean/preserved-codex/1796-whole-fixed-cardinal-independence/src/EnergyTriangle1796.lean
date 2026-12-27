import EnergyClarkson1796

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

theorem quadratic_mix {x' y' : MagnitudeCut s} (h : a+b = 1) (k : d ≤ a*x' + b*y') :
    d*d ≤ a*(x'*x') + b*(y'*y') := by
  have s1 : x'*y' + y'*x' ≤ x'*x' + y'*y' := by
    rcases val_compare x' y' with l|l
    · exact val_rearrange l l
    rw [Lean.Grind.Semiring.add_comm (x'*y'),Lean.Grind.Semiring.add_comm (x'*x')]
    exact val_rearrange l l
  have i := val_add (val_refl (a*a*(x'*x')+b*b*(y'*y'))) (val_mul (a*b) s1)
  have lhs : (a*a*(x'*x')+b*b*(y'*y'))+a*b*(x'*y'+y'*x') =
      (a*x' + b*y')*(a*x' + b*y') := by grind
  have rhs : (a*a*(x'*x')+b*b*(y'*y'))+a*b*(x'*x'+y'*y') =
      (a+b)*(a*(x'*x')+b*(y'*y')) := by grind
  rw [lhs,rhs,h,MagnitudeCut.one_mul] at i
  exact val_trans (val_mul_both k k) i

theorem mix_unit (e : Bound o B x 1) (f : Bound o B y 1) (h : a+b = 1)
    (k : ∀ i hi, z.get i hi ≤ a * x.get i hi + b * y.get i hi) : Bound o B z 1 := by
  intro u p v
  obtain ⟨D,d,x'⟩ := score_read x u
  obtain ⟨E,g,y'⟩ := score_read y u
  obtain ⟨F,j,z'⟩ := score_read z u
  obtain ⟨X,q⟩ := D.stretch a
  obtain ⟨Y,r⟩ := E.stretch b
  obtain ⟨A,t⟩ := X.plus Y
  have l : F.sum ≤ A.sum := by
    apply Vec.sum_mono
    intro i hi
    rw [z' _ hi,t _ hi,q _ hi,r _ hi,x' _ hi,y' _ hi]
    have m := val_mul (u.get _ hi) (quadratic_mix h (k i hi))
    rw [Lean.Grind.Semiring.left_distrib,← MagnitudeCut.mul_assoc (u.get _ hi) a,
      ← MagnitudeCut.mul_assoc (u.get _ hi) b,MagnitudeCut.mul_comm (u.get _ hi) a,
      MagnitudeCut.mul_comm (u.get _ hi) b,MagnitudeCut.mul_assoc a,MagnitudeCut.mul_assoc b] at m
    exact m
  rw [j,Vec.sum_add t,Vec.sum_scale _ q,Vec.sum_scale _ r,d,g] at l
  have u' := val_trans l (val_add (val_mul a (e _ _ v)) (val_mul b (f _ _ v)))
  rw [show a*(p+1)+b*(p+1) = (a+b)*(p+1) by grind,h,MagnitudeCut.one_mul] at u'
  exact u'

theorem bound_normalize (h : Bound o B x (o.atCut a))
    (k : a = 0 → ∀ i hi, x.get i hi = 0) :
    ∃ v : Vec s W, Bound o B v 1 ∧ ∀ i hi, x.get i hi = a * v.get i hi := by
  by_cases n : a = 0
  · rw [n,o.zero] at h
    exact ⟨x,fun _ _ j => val_trans (h _ _ j) (val_add (val_refl _) (val_zero _)),fun i hi =>
      by rw [n,k n i hi,Lean.Grind.Semiring.zero_mul]⟩
  obtain ⟨t,e⟩ := val_inverse n
  obtain ⟨v,u⟩ := x.stretch t
  have b := h.scale t u
  rw [← o.mul,e,o.one] at b
  exact ⟨_,b,fun _ hi => by
    rw [u _ hi,← MagnitudeCut.mul_assoc,MagnitudeCut.mul_comm a,e,MagnitudeCut.one_mul]⟩

theorem bound_triangle (h : Bound o B x (o.atCut a)) (k : Bound o B y (o.atCut b))
    (nx : a = 0 → ∀ i hi, x.get i hi = 0) (ny : b = 0 → ∀ i hi, y.get i hi = 0)
    (l : ∀ i hi, z.get i hi ≤ x.get i hi + y.get i hi) :
    Bound o B z (o.atCut (a+b)) := by
  by_cases p : a+b = 0
  · have ea := val_unique (val_trans (val_left a b) (p.symm ▸ val_refl 0 : a+b ≤ 0)) (val_zero _)
    have eb := val_unique (val_trans (val_left b a) (by
      rw [Lean.Grind.Semiring.add_comm b a,p]; exact val_refl _)) (val_zero _)
    have ez : z = x := Vec.unique fun i hi => by
      have f := l _ hi
      rw [ny eb _ hi,Lean.Grind.Semiring.add_zero] at f
      rw [nx ea _ hi] at f ⊢
      exact val_unique f (val_zero _)
    rw [ez,eb,Lean.Grind.Semiring.add_zero]
    exact h
  obtain ⟨t,r⟩ := val_inverse p
  obtain ⟨u,m,f⟩ := bound_normalize h nx
  obtain ⟨v,n,g⟩ := bound_normalize k ny
  obtain ⟨w,e⟩ := z.stretch t
  have b' : t*a+t*b = 1 := by rw [← Lean.Grind.Semiring.left_distrib,r]
  have j : Bound o B w 1 := mix_unit m n b' (fun i hi => by
    have i' := val_mul t (l _ hi)
    rw [f _ hi,g _ hi,Lean.Grind.Semiring.left_distrib,
      ← MagnitudeCut.mul_assoc,← MagnitudeCut.mul_assoc] at i'
    rw [e _ hi]
    exact i')
  have j' := j.scale (y := z) (a+b) (fun _ hi => by
    rw [e _ hi,← MagnitudeCut.mul_assoc,MagnitudeCut.mul_comm (a+b),r,MagnitudeCut.one_mul])
  rw [Lean.Grind.Semiring.mul_one] at j'
  exact j'

end IU1796.Lower
