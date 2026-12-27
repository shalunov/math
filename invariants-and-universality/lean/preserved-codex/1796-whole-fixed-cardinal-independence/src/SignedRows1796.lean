import HalfCoordinates1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {s : ScalarSystem M} {o : Curve s} {c : AxisField s} {x y z W B F A d : M.obj}
variable {a b : MagnitudeCut s} {v u r : Vec s W}

structure Captures (c : AxisField s) (x : M.obj) (v : Vec s W) : Prop where
  map : M.Map x W c.S
  mag : ∀ i hi, v.get i hi = c.mag (map.2 _ hi).1

def ReadsLength (c : AxisField s) (o : Curve s) (W B x : M.obj) (a : MagnitudeCut s) :=
  ∃ v : Vec s W, Captures c x v ∧ Length o B v a

theorem ReadsLength.unique (p : ReadsLength c o W B x a) (q : ReadsLength c o W B x b) :
    a = b := by
  obtain ⟨v,h,e⟩ := p
  obtain ⟨u,k,f⟩ := q
  have t : v = u := Vec.unique fun _ hi => by rw [h.mag _ hi,k.mag _ hi]
  exact e.unique (t.symm ▸ f)

theorem Captures.intro (m : M.Map x W c.S) (t : ∀ i, M.mem i W →
    M.app v.raw i = M.app c.A (M.app x i)) : Captures c x v :=
  ⟨m,fun _ hi => MagnitudeCut.unique (t _ hi)⟩

theorem Captures.raw (p : Captures c x v) (i) (hi : M.mem i W) :
    M.app v.raw i = M.app c.A (M.app x i) := congrArg MagnitudeCut.obj (p.mag i hi)

theorem Captures.zero (p : Captures c x v) {i} (hi : M.mem i W) :
    v.get i hi = 0 ↔ M.app x i = c.group.id := by
  rw [p.mag _ hi,c.mag_zero]

theorem captures_of_finite (m : M.Map x W c.S) (j : FiniteSet M F)
    (t : ∀ i, M.mem i W → ¬ M.mem i F → M.app x i = c.group.id) :
    ∃ v : Vec s W, Captures c x v := by
  obtain ⟨y,h,k⟩ := precompose m c.abs.1
  refine ⟨⟨y,h,F,j,?_⟩,Captures.intro m k⟩
  intro i hi n
  exact (k _ hi).trans (congrArg MagnitudeCut.obj ((c.mag_zero (m.2 _ hi).1).mpr (t _ hi n)))

def RowSet (c : AxisField s) (o : Curve s) (W B A d : M.obj) :=
  (∀ x, M.mem x A ↔ ∃ a, ReadsLength c o W B x a) ∧ M.Map d A s.R ∧
    ∀ x, ∀ a : MagnitudeCut s, ReadsLength c o W B x a → M.app d x = a.obj

theorem readings (c : AxisField s) (o : Curve s) (W B : M.obj) :
    ∃ U Y, (∀ x, M.mem x U ↔ M.Map x W c.S) ∧
      ∀ x, M.Map x W c.S → ∀ a : MagnitudeCut s, M.atPair Y x a.obj ↔ ReadsLength c o W B x a := by
  obtain ⟨F,h⟩ := bank_exists s W
  obtain ⟨L,l⟩ := length_graph h o B
  obtain ⟨U,u⟩ := M.map_space W c.S
  obtain ⟨Y,q⟩ := M.relate U s.R (push F (push L (M.env c.A)))
    (fun w => ∃ t, M.mem t (w 2) ∧ M.atPair (w 3) t (w 1) ∧
      ∀ i r a, M.atPair (w 0) i r → M.atPair (w 4) r a → M.atPair t i a) (by sets16410)
  change M.Rel U s.R Y (fun x a => ∃ t, M.mem t F ∧ M.atPair L t a ∧
      ∀ i r b, M.atPair x i r → M.atPair c.A r b → M.atPair t i b) at q
  refine ⟨U,Y,u,?_⟩
  intro x m a
  rw [q.2 _ _ ((u _).mpr m) a.valid]
  constructor
  · rintro ⟨t,k,p,j⟩
    obtain ⟨v,rfl⟩ := (h _).mp k
    exact ⟨v,Captures.intro m (fun i hi => map_at v.map (j _ _ _ (m.2 _ hi).2
      (c.abs.1.2 _ (m.2 _ hi).1).2)),(l v a).mp p⟩
  rintro ⟨v,p,t⟩
  refine ⟨_,h.contains v,(l v a).mpr t,?_⟩
  intro i r b k j
  have g := (pair_domain m k).1
  rw [← map_at m k] at j
  rw [← map_at c.abs.1 j,← p.raw i g]
  exact (v.map.2 _ g).2

end IU1796.Lower
