import VectorSums1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {W : M.obj} {x y z u v : Vec s W}

theorem Vec.sum_compare (h : ∀ i hi, x.get i hi + y.get i hi ≤ z.get i hi + u.get i hi) :
    x.sum + y.sum ≤ z.sum + u.sum := by
  obtain ⟨a,e⟩ := x.plus y
  obtain ⟨b,f⟩ := z.plus u
  rw [← Vec.sum_add e,← Vec.sum_add f]
  exact Vec.sum_mono fun i hi => by rw [e _ hi,f _ hi]; exact h _ hi

theorem Vec.sum_eq_add (h : ∀ i hi, x.get i hi + y.get i hi = z.get i hi + u.get i hi) :
    x.sum + y.sum = z.sum + u.sum :=
  val_unique (Vec.sum_compare (fun i hi => by rw [h _ hi]; exact val_refl _))
    (Vec.sum_compare (fun i hi => by rw [h _ hi]; exact val_refl _))

theorem Vec.quadratic (x u : Vec s W) :
    ∃ y : Vec s W, ∀ i hi, y.get i hi = u.get i hi * (x.get i hi * x.get i hi) := by
  obtain ⟨r,h⟩ := x.times x
  obtain ⟨y,k⟩ := u.times r
  exact ⟨y,fun i hi => by rw [k _ hi,h _ hi]⟩

noncomputable def score (x u : Vec s W) : MagnitudeCut s :=
  (Classical.choose (x.quadratic u)).sum

noncomputable def moment (o : Curve s) (x : Vec s W) : MagnitudeCut s :=
  (Classical.choose (x.raise o)).sum

theorem score_read (x u : Vec s W) :
    ∃ y : Vec s W, y.sum = score x u ∧ ∀ i hi, y.get i hi = u.get i hi * (x.get i hi * x.get i hi) :=
  ⟨_,rfl,Classical.choose_spec (x.quadratic u)⟩

theorem moment_read (o : Curve s) (x : Vec s W) :
    ∃ y : Vec s W, y.sum = moment o x ∧ ∀ i hi, y.get i hi = o.atCut (x.get i hi) :=
  ⟨_,rfl,Classical.choose_spec (x.raise o)⟩

theorem score_scale (u : Vec s W) {a : MagnitudeCut s}
    (h : ∀ i hi, y.get i hi = a*x.get i hi) :
    score y u = a*a*score x u := by
  obtain ⟨A,e,f⟩ := score_read x u
  obtain ⟨B,k,p⟩ := score_read y u
  rw [← e,← k]
  apply Vec.sum_scale
  intro i hi
  rw [p _ hi,f _ hi,h _ hi]
  grind

theorem score_cost (x : Vec s W) {a : MagnitudeCut s}
    (h : ∀ i hi, v.get i hi = a*u.get i hi) :
    score x v = a*score x u := by
  obtain ⟨A,e,f⟩ := score_read x u
  obtain ⟨B,k,p⟩ := score_read x v
  rw [← e,← k]
  apply Vec.sum_scale
  intro i hi
  rw [p _ hi,f _ hi,h _ hi,MagnitudeCut.mul_assoc]

theorem moment_scale (o : Curve s) {a : MagnitudeCut s}
    (h : ∀ i hi, y.get i hi = a*x.get i hi) :
    moment o y = o.atCut a * moment o x := by
  obtain ⟨A,e,f⟩ := moment_read o x
  obtain ⟨B,k,p⟩ := moment_read o y
  rw [← e,← k]
  exact Vec.sum_scale _ fun i hi => by rw [p _ hi,f _ hi,h _ hi,o.mul]

end IU1796.Lower
