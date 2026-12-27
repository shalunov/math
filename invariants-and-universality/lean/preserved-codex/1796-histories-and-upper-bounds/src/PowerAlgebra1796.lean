import RegularCarrier1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G : GroupCode M) {A W : M.obj}

structure PowerAlgebra (D : GroupCode M) (W : M.obj) : Prop where
  map : ∀ x, M.mem x D.carrier → M.Map x W G.carrier
  unit : ∀ Y, M.mem Y W → M.app D.id Y = G.id
  inv : ∀ x, M.mem x D.carrier → ∀ Y, M.mem Y W → M.app (D.inverse x) Y = G.inverse (M.app x Y)
  mul : ∀ x y, M.mem x D.carrier → M.mem y D.carrier → ∀ Y, M.mem Y W →
    M.app (D.prod x y) Y = G.prod (M.app x Y) (M.app y Y)

theorem Pointwise.group (h : Pointwise G W A) :
    ∃ D : GroupCode M, D.carrier = A ∧ PowerAlgebra G D W := by
  obtain ⟨e,he,unit⟩ := h.unit
  obtain ⟨P,p⟩ := M.cartesian A A
  let Val (x y z : M.obj) := ∀ Y a b c, M.atPair x Y a → M.atPair y Y b →
    M.atPair z Y c → Mult M G.mul a b c
  obtain ⟨R,r⟩ := M.relate P A (M.env G.mul)
    (fun s => ∃ x y, s 0 = M.ordered x y ∧
      ∀ Y a b c, M.atPair x Y a → M.atPair y Y b → M.atPair (s 1) Y c → Mult M (s 2) a b c)
    (by unfold Mult; sets16410)
  change M.Rel P A R (fun v z => ∃ x y, v = M.ordered x y ∧ Val x y z) at r
  obtain ⟨m,mm,prod⟩ := ZFCModel.select r (fun v hv => by
    obtain ⟨x,y,hx,hy,rfl⟩ := (p _).mp hv
    obtain ⟨z,hz,d⟩ := h.product _ _ hx hy
    refine ⟨z,hz,x,y,rfl,?_⟩
    intro Y a b c l t u
    have w := (pair_domain (h.map _ hx) l).1
    rw [← map_at (h.map _ hx) l,← map_at (h.map _ hy) t,← map_at (h.map _ hz) u]
    exact (mult_iff G ((h.map _ hx).2 _ w).1 ((h.map _ hy).2 _ w).1).mpr (d _ w).symm)
  obtain ⟨T,t⟩ := M.relate A A (M.env G.inv)
    (fun s => ∀ Y a b, M.atPair (s 0) Y a → M.atPair (s 1) Y b → M.atPair (s 2) a b)
    (by sets16410)
  change M.Rel A A T (fun x y => ∀ Y a b, M.atPair x Y a → M.atPair y Y b →
    M.atPair G.inv a b) at t
  obtain ⟨i,mi,inv⟩ := ZFCModel.select t (fun x hx => by
    obtain ⟨z,hz,d⟩ := h.inverse _ hx
    refine ⟨z,hz,?_⟩
    intro Y a b l u
    have w := (pair_domain (h.map _ hx) l).1
    rw [← map_at (h.map _ hx) l,← map_at (h.map _ hz) u,d _ w]
    exact (G.unary.2 _ ((h.map _ hx).2 _ w).1).2)
  have mul {x y} (hx : M.mem x A) (hy : M.mem y A) : M.mem (M.productAt m x y) A :=
    (mm.2 _ (prod_hit p hx hy)).1
  have mval {x y Y} (hx : M.mem x A) (hy : M.mem y A) (w : M.mem Y W) :
      M.app (M.productAt m x y) Y = G.prod (M.app x Y) (M.app y Y) := by
    obtain ⟨_,_,eq,a⟩ := prod _ (prod_hit p hx hy)
    obtain ⟨rfl,rfl⟩ := ordered_inj eq
    have u := (h.map _ hx).2 _ w
    have v := (h.map _ hy).2 _ w
    exact ((mult_iff G u.1 v.1).mp (a _ _ _ _ u.2 v.2 ((h.map _ (mul hx hy)).2 _ w).2)).symm
  have ival {x Y} (hx : M.mem x A) (w : M.mem Y W) :
      M.app (M.app i x) Y = G.inverse (M.app x Y) :=
    (map_at G.unary (inv _ hx _ _ _ ((h.map _ hx).2 _ w).2
      ((h.map _ (mi.2 _ hx).1).2 _ w).2)).symm
  have val {x Y} (hx : M.mem x A) (w : M.mem Y W) := ((h.map _ hx).2 _ w).1
  have ext {x y} (hx : M.mem x A) (hy : M.mem y A) := map_unique (h.map _ hx) (h.map _ hy)
  refine ⟨⟨A,m,e,i,he,⟨P,p,mm⟩,mi,?_,?_,?_⟩,rfl,h.map,unit,
    fun _ hx _ w => ival hx w,fun _ _ hx hy _ w => mval hx hy w⟩
  · intro x y z hx hy hz
    apply ext (mul (mul hx hy) hz) (mul hx (mul hy hz))
    intro Y w
    rw [mval (mul hx hy) hz w,mval hx (mul hy hz) w,mval hx hy w,mval hy hz w]
    exact assoc G (val hx w) (val hy w) (val hz w)
  · intro x hx
    constructor
    · apply ext (mul he hx) hx
      intro Y w
      rw [mval he hx w,unit _ w]
      exact (G.unit_law _ (val hx w)).1
    · apply ext (mul hx he) hx
      intro Y w
      rw [mval hx he w,unit _ w]
      exact (G.unit_law _ (val hx w)).2
  · intro x hx
    have a := (mi.2 _ hx).1
    constructor
    · apply ext (mul a hx) he
      intro Y w
      rw [mval a hx w,ival hx w,unit _ w]
      exact (G.inv_law _ (val hx w)).1
    · apply ext (mul hx a) he
      intro Y w
      rw [mval hx a w,ival hx w,unit _ w]
      exact (G.inv_law _ (val hx w)).2

end IU1796.History
