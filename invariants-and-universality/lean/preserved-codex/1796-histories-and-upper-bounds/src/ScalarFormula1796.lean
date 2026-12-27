import InternalClarkson1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R A m f g w σ d a b x y u : M.obj} (G : GroupCode M)

theorem binary_read {B C P : M.obj} (r : M.Product A B P) (t : M.Map m P C)
    (hx : M.mem x A) (hy : M.mem y B) : Mult M m x y u ↔ joinVal M m x y = u := by
  constructor
  · rintro ⟨_,rfl,z⟩
    exact map_at t z
  · rintro rfl
    exact ⟨_,rfl,(t.2 _ (prod_hit r hx hy)).2⟩

theorem Action.read (s : Action G R σ) (ha : M.mem a R) (hx : M.mem x G.carrier) :
    Mult M σ a x u ↔ joinVal M σ a x = u := by
  obtain ⟨_,p,k⟩ := s
  exact binary_read p k ha hx

theorem RealOp.read {op : Radius M → Radius M → Radius M → Prop}
    (s : RealOp M Q R f op) (ha : M.mem a R) (hb : M.mem b R) :
    Mult M f a b u ↔ joinVal M f a b = u := by
  obtain ⟨_,p,k⟩ := s.2.1
  exact binary_read p k ha hb

def ScalarFormula (M : ZFCModel.{0}) (Q R f g w A m i σ : M.obj) :=
  (∀ x, M.mem x A → Mult M σ Q x i ∧ Mult M σ w x x) ∧
  (∀ a b x, M.mem a R → M.mem b R → M.mem x A →
    ∃ y z c d v, Mult M σ a x y ∧ Mult M σ b x z ∧ Mult M f a b c ∧ Mult M g a b d ∧
      Mult M m y z v ∧ Mult M σ c x v ∧ ∃ t, Mult M σ a z t ∧ Mult M σ d x t) ∧
  ∀ a x y, M.mem a R → M.mem x A → M.mem y A →
    ∃ u v z b, Mult M σ a x u ∧ Mult M σ a y v ∧ Mult M m x y z ∧
      Mult M m u v b ∧ Mult M σ a z b

theorem dScalarFormula (M : ZFCModel.{0}) (Q R f g w A m i σ : Nat) :
    M.D (fun s => ScalarFormula M (s Q) (s R) (s f) (s g) (s w) (s A) (s m) (s i) (s σ)) := by
  unfold ScalarFormula Mult
  sets16410

theorem scalar_iff (c : Coefficients M Q R f g w) (s : Action G R σ) :
    ScalarFormula M Q R f g w G.carrier G.mul G.id σ ↔ ScalarLaws G Q R f g w σ := by
  constructor
  · rintro ⟨k,o,p⟩
    have aux (a b x) (ha : M.mem a R) (hb : M.mem b R) (hx : M.mem x G.carrier) :
        joinVal M σ (joinVal M f a b) x = G.prod (joinVal M σ a x) (joinVal M σ b x) ∧
        joinVal M σ (joinVal M g a b) x = joinVal M σ a (joinVal M σ b x) := by
      obtain ⟨y,z,j,d,v,h,l,t,r,m,e,u,f',g'⟩ := o _ _ _ ha hb hx
      obtain rfl := (s.read G ha hx).mp h
      obtain rfl := (s.read G hb hx).mp l
      obtain rfl := (c.add.read ha hb).mp t
      obtain rfl := (c.times.read ha hb).mp r
      obtain rfl := (mult_iff G (s.mem G ha hx) (s.mem G hb hx)).mp m
      obtain rfl := (s.read G ha (s.mem G hb hx)).mp f'
      exact And.intro ((s.read G (c.add.closed ha hb) hx).mp e)
        ((s.read G (c.times.closed ha hb) hx).mp g')
    refine ⟨fun _ hx => (s.read G c.zero hx).mp (k _ hx).1,
      fun _ hx => (s.read G c.one hx).mp (k _ hx).2,
      fun _ _ _ ha hb hx => (aux _ _ _ ha hb hx).1,
      fun _ _ _ ha hb hx => (aux _ _ _ ha hb hx).2,?_⟩
    intro a x y ha hx hy
    obtain ⟨u,v,z,b,i,j,h,l,t⟩ := p _ _ _ ha hx hy
    obtain rfl := (s.read G ha hx).mp i
    obtain rfl := (s.read G ha hy).mp j
    obtain rfl := (mult_iff G hx hy).mp h
    obtain rfl := (mult_iff G (s.mem G ha hx) (s.mem G ha hy)).mp l
    exact (s.read G ha (product_mem G hx hy)).mp t
  intro h
  exact ⟨fun _ hx => ⟨(s.read G c.zero hx).mpr (h.zero _ hx),(s.read G c.one hx).mpr (h.one _ hx)⟩,
    fun _ _ _ ha hb hx => ⟨_,_,_,_,_,(s.read G ha hx).mpr rfl,(s.read G hb hx).mpr rfl,
      (c.add.read ha hb).mpr rfl,(c.times.read ha hb).mpr rfl,
      (mult_iff G (s.mem G ha hx) (s.mem G hb hx)).mpr rfl,
      (s.read G (c.add.closed ha hb) hx).mpr (h.add _ _ _ ha hb hx),
      _,(s.read G ha (s.mem G hb hx)).mpr rfl,
      (s.read G (c.times.closed ha hb) hx).mpr (h.mul _ _ _ ha hb hx)⟩,
    fun _ _ _ ha hx hy => ⟨_,_,_,_,(s.read G ha hx).mpr rfl,(s.read G ha hy).mpr rfl,
      (mult_iff G hx hy).mpr rfl,(mult_iff G (s.mem G ha hx) (s.mem G ha hy)).mpr rfl,
      (s.read G ha (product_mem G hx hy)).mpr (h.dist _ _ _ ha hx hy)⟩⟩

end IU1796.History
