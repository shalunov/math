import EnergyForms1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {W B I : M.obj}

theorem Vec.splice (x y : Vec s W) (I : M.obj) :
    ∃ z : Vec s W, ∀ i hi,
      (M.mem i I → z.get i hi = x.get i hi) ∧ (¬ M.mem i I → z.get i hi = y.get i hi) := by
  obtain ⟨r,h⟩ := M.relate W s.R (push x.raw (push y.raw (M.env I)))
    (fun b => (M.mem (b 0) (b 4) → M.atPair (b 2) (b 0) (b 1)) ∧
      (¬M.mem (b 0) (b 4) → M.atPair (b 3) (b 0) (b 1))) (by sets16410)
  change M.Rel W s.R r (fun i z => (M.mem i I → M.atPair x.raw i z) ∧
    (¬M.mem i I → M.atPair y.raw i z)) at h
  obtain ⟨g,m,q⟩ := ZFCModel.select h (fun i hi => by
    by_cases c : M.mem i I
    · exact ⟨_,(x.map.2 _ hi).1,fun _ => (x.map.2 _ hi).2,fun n => (n c).elim⟩
    exact ⟨_,(y.map.2 _ hi).1,fun n => (c n).elim,fun _ => (y.map.2 _ hi).2⟩)
  obtain ⟨A,ha,p⟩ := x.fin
  obtain ⟨D,hd,k⟩ := y.fin
  refine ⟨⟨g,m,_,finite_union ha hd,?_⟩,fun i hi =>
    ⟨fun c => MagnitudeCut.unique (map_at x.map ((q i hi).1 c)).symm,
      fun c => MagnitudeCut.unique (map_at y.map ((q i hi).2 c)).symm⟩⟩
  intro i hi no
  by_cases c : M.mem i I
  · exact (map_at x.map ((q i hi).1 c)).symm.trans
      (p _ hi (fun n => no ((pair_union _ _ _ _).mpr (.inl n))))
  exact (map_at y.map ((q i hi).2 c)).symm.trans
    (k _ hi (fun n => no ((pair_union _ _ _ _).mpr (.inr n))))

theorem vec_zero (s : ScalarSystem M) (W : M.obj) :
    ∃ z : Vec s W, ∀ i hi, z.get i hi = 0 := by
  obtain ⟨d,h,e⟩ := constant_graph W s.coeff.zero
  exact ⟨⟨d,h,_,finite_nat M.laws.infinity.1.1,fun _ u _ => e _ u⟩,
    fun _ u => MagnitudeCut.unique (e _ u)⟩

def Thin (B : M.obj) (x : Vec s W) :=
  ∀ D, M.mem D B → ∀ i j hi hj, M.mem i D → M.mem j D →
    x.get i hi ≠ 0 → x.get j hj ≠ 0 → i = j

def Price (o : Curve s) (B : M.obj) (w : Vec s W) (a : MagnitudeCut s) :=
  ∀ x : Vec s W, Thin B x → score x w ≤ a + moment o x

variable {x y : Vec s W}

theorem thin_sub (h : Thin B x)
    (v : ∀ i hi, x.get i hi = 0 → y.get i hi = 0) : Thin B y :=
  fun D d i j hi hj h1 h2 n1 n2 => h D d i j hi hj h1 h2
    (fun z => n1 (v i hi z)) (fun z => n2 (v j hj z))

theorem vec_max (x y : Vec s W) :
    ∃ I, (∀ i hi, M.mem i I ↔ y.get i hi ≤ x.get i hi) ∧
    ∃ z : Vec s W, ∀ i hi, (M.mem i I → z.get i hi = x.get i hi) ∧
        (¬M.mem i I → z.get i hi = y.get i hi) := by
  obtain ⟨I,w⟩ := M.cut W (push x.raw (M.env y.raw))
    (fun u => ∃ a b, M.atPair (u 1) (u 0) a ∧ M.atPair (u 2) (u 0) b ∧ M.sub a b) (by sets16410)
  change ∀ i, M.mem i I ↔ M.mem i W ∧ ∃ a b, M.atPair x.raw i a ∧ M.atPair y.raw i b ∧ M.sub a b at w
  refine ⟨I,?_,x.splice y I⟩
  intro i hi
  rw [w,and_iff_right hi]
  constructor
  · rintro ⟨a,b,g,h,k⟩
    rw [← map_at x.map g,← map_at y.map h] at k
    exact k
  exact fun k => ⟨_,_,(x.map.2 _ hi).2,(y.map.2 _ hi).2,k⟩

end IU1796.Lower
