import PowerGap1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {W i A : M.obj}

structure Vec (s : ScalarSystem M) (W : M.obj) where
  raw : M.obj
  map : M.Map raw W s.R
  fin : ∃ A, FiniteSet M A ∧ ∀ i, M.mem i W → ¬ M.mem i A → M.app raw i = s.Q

def Vec.get (x : Vec s W) (i : M.obj) (h : M.mem i W) : MagnitudeCut s :=
  ⟨M.app x.raw i,(x.map.2 _ h).1⟩

theorem Vec.get_eq (x : Vec s W) (hi : M.mem i W) :
    x.get i hi = 0 ↔ M.app x.raw i = s.Q :=
  ⟨fun e => congrArg MagnitudeCut.obj e,fun e => MagnitudeCut.unique e⟩

theorem finite_le {A B : M.obj} (h : M.AtMost A B) (v : FiniteSet M B) : FiniteSet M A := by
  obtain ⟨n,hn,e⟩ := v
  exact finite_of_le (ZFCModel.trans h (small_of_equinum e)) hn

theorem Vec.support (x : Vec s W) :
    ∃ A, FiniteSet M A ∧ SupportOf M W s.Q x.raw A := by
  obtain ⟨B,b⟩ := M.cut W (push x.raw (M.env s.Q))
    (fun u => ¬ M.atPair (u 1) (u 0) (u 2)) (by sets16410)
  change ∀ i, M.mem i B ↔ M.mem i W ∧ ¬ M.atPair x.raw i s.Q at b
  obtain ⟨A,t,k⟩ := x.fin
  refine ⟨B,finite_le (sub_bound ?_) t,?_⟩
  · intro i hi
    obtain ⟨h,n⟩ := (b _).mp hi
    exact byContradiction fun r => n (k _ h r ▸ (x.map.2 _ h).2)
  intro i
  rw [b]
  exact and_congr_right (fun h =>
    ⟨fun n e => n (e ▸ (x.map.2 _ h).2),fun n e => n (map_at x.map e)⟩)

theorem Vec.total (x : Vec s W) :
    ∃ z : MagnitudeCut s, FiniteMoment M s.Q s.R s.f W x.raw z.obj := by
  obtain ⟨A,t,b⟩ := x.support
  obtain ⟨u,v,l⟩ := finite_total s.coeff.add s.coeff.line x.map b t
  exact ⟨⟨_,v⟩,x.map,v,l⟩

noncomputable def Vec.sum (x : Vec s W) : MagnitudeCut s := Classical.choose x.total

theorem Vec.read (x : Vec s W) : FiniteMoment M s.Q s.R s.f W x.raw x.sum.obj :=
  Classical.choose_spec x.total

theorem Vec.sum_eq (x : Vec s W) {z} (h : M.mem z s.R)
    (e : Total M M.empty M.omega W s.Q s.R s.f x.raw z) : x.sum.obj = z :=
  total_unique s.coeff.add s.coeff.line x.read ⟨x.map,h,e⟩

theorem Vec.sum_zero (x : Vec s W) (z : ∀ i hi, x.get i hi = 0) : x.sum = 0 :=
  MagnitudeCut.unique ((x.read.2.2.zero s.coeff.add s.coeff.line x.map).mpr
    (fun i hi => (x.get_eq hi).mp (z i hi)))

theorem Vec.delta_sum (x : Vec s W) (hi : M.mem i W)
    (e : ∀ j hj, j ≠ i → x.get j hj = 0) : x.sum = x.get i hi :=
  MagnitudeCut.unique (x.read.2.2.single s.coeff.add s.coeff.line x.map hi
    (fun j hj ne => (x.get_eq hj).mp (e j hj ne)))

theorem Vec.unique {x y : Vec s W} (e : ∀ i hi, x.get i hi = y.get i hi) : x = y := by
  have u := map_unique x.map y.map (fun i hi => congrArg MagnitudeCut.obj (e i hi))
  cases x
  cases y
  cases u
  rfl

theorem Vec.finite {x : M.obj} (h : M.Map x W s.R)
    (v : ∃ A, FiniteSet M A ∧ ∀ i, M.mem i W → ¬ M.mem i A → M.app x i = s.Q) :
    ∃ y : Vec s W, y.raw = x := ⟨⟨x,h,v⟩,rfl⟩

end IU1796.Lower
