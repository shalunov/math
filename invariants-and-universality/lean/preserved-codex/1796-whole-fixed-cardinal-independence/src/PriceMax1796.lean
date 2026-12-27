import PriceSplit1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {o : Curve s} {W B I : M.obj}
variable {a b : MagnitudeCut s} {x y z : Vec s W}

theorem price_combine (u : Price o B x a) (v : Price o B y b)
    (e : ∀ i hi, (M.mem i I → z.get i hi = x.get i hi) ∧
      (¬M.mem i I → z.get i hi = y.get i hi)) :
    Price o B z (a+b) := by
  intro t h
  obtain ⟨q,n⟩ := vec_zero s W
  obtain ⟨r,d⟩ := t.splice q I
  obtain ⟨l,f⟩ := q.splice t I
  have i := u r (thin_sub h (y := r) (fun i hi m => by
    by_cases k : M.mem i I
    · exact ((d i hi).1 k).trans m
    exact ((d i hi).2 k).trans (n _ hi)))
  have j := v l (thin_sub h (y := l) (fun i hi m => by
    by_cases k : M.mem i I
    · exact ((f i hi).1 k).trans (n _ hi)
    exact ((f i hi).2 k).trans m))
  have score_eq : score t z = score r x + score l y := by
    obtain ⟨A,p,t1⟩ := score_read t z
    obtain ⟨C,w,t2⟩ := score_read r x
    obtain ⟨D,k,t3⟩ := score_read l y
    rw [← p,← w,← k]
    apply Vec.sum_add
    intro m hm
    rw [t1 _ hm,t2 _ hm,t3 _ hm]
    by_cases s : M.mem m I
    · rw [(e _ hm).1 s,(d _ hm).1 s,(f _ hm).1 s,n _ hm]
      grind
    rw [(e _ hm).2 s,(d _ hm).2 s,(f _ hm).2 s,n _ hm]
    grind
  have moment_eq : moment o t = moment o r + moment o l := by
    obtain ⟨A,p,t1⟩ := moment_read o t
    obtain ⟨C,w,t2⟩ := moment_read o r
    obtain ⟨D,k,t3⟩ := moment_read o l
    rw [← p,← w,← k]
    apply Vec.sum_add
    intro m hm
    rw [t1 _ hm,t2 _ hm,t3 _ hm]
    by_cases s : M.mem m I
    · rw [(d _ hm).1 s,(f _ hm).1 s,n _ hm,o.zero,Lean.Grind.Semiring.add_zero]
    rw [(d _ hm).2 s,(f _ hm).2 s,n _ hm,o.zero,Lean.Grind.Semiring.add_comm,Lean.Grind.Semiring.add_zero]
  rw [score_eq,moment_eq,show a+b+(moment o r + moment o l) =
    (a+moment o r)+(b+moment o l) by grind]
  exact val_add i j

theorem price_max (u : Price o B x a) (v : Price o B y b) :
    ∃ z : Vec s W, Price o B z (a+b) ∧
      ∀ i hi, x.get i hi ≤ z.get i hi ∧ y.get i hi ≤ z.get i hi := by
  obtain ⟨I,e,z,t⟩ := vec_max x y
  refine ⟨_,price_combine u v t,?_⟩
  intro i hi
  by_cases h : M.mem i I
  · rw [(t _ hi).1 h]
    exact ⟨val_refl _,(e _ hi).mp h⟩
  rw [(t _ hi).2 h]
  exact ⟨(val_compare _ _).resolve_right (fun n => h ((e _ hi).mpr n)),val_refl _⟩

theorem price_scale (p : Price o B x a) {d t : MagnitudeCut s}
    (h : ∀ i hi, y.get i hi = (t*(d*d)) * x.get i hi)
    (dt : t*o.atCut d = 1) :
    Price o B y (t*a) := by
  intro u w
  obtain ⟨v,e⟩ := u.stretch d
  have j := p v (thin_sub w (y := v) (fun i hi k => by
    rw [e _ hi,k,Lean.Grind.Semiring.mul_zero]))
  have l := val_mul t j
  rw [score_scale _ e,moment_scale o e,Lean.Grind.Semiring.left_distrib,
    ← MagnitudeCut.mul_assoc t (o.atCut d),dt,MagnitudeCut.one_mul,
    ← MagnitudeCut.mul_assoc] at l
  rw [score_cost _ h]
  exact l

end IU1796.Lower
