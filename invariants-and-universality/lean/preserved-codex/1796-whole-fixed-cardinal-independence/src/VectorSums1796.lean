import VectorOps1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {W : M.obj} {x y z : Vec s W}

theorem Vec.sum_add (h : ∀ i hi, z.get i hi = x.get i hi + y.get i hi) :
    z.sum = x.sum + y.sum := by
  have c := s.coeff
  have code : Four M s.R (fun a b d _ => d = joinVal M s.f a b) := by
    obtain ⟨P,p⟩ := M.cartesian s.R s.R
    obtain ⟨r,k⟩ := M.relate P P (M.env s.f)
      (fun u => ∃ d e, u 1 = M.ordered d e ∧ M.atPair (u 2) (u 0) d) (by sets16410)
    change M.Rel P P r (fun i j => ∃ d e, j = M.ordered d e ∧ M.atPair s.f i d) at k
    obtain ⟨_,u,v⟩ := c.add.2.1
    refine ⟨r,fun a b d e ha hb hd he =>
      (k.2 _ _ (prod_hit p ha hb) (prod_hit p hd he)).trans ?_⟩
    constructor
    · rintro ⟨_,_,eq,t⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj eq
      exact (map_at v t).symm
    rintro rfl
    exact ⟨_,_,rfl,(v.2 _ (prod_hit u ha hb)).2⟩
  apply MagnitudeCut.unique
  refine four_totals c.add c.line x.read y.read z.read z.read code
    (c.add.add_zero c.line c.zero).symm ?_ (fun i hi => congrArg MagnitudeCut.obj (h i hi))
  intro a b d _ e f g _ ha hb _ _ he hf _ _ l t
  rw [l,t,c.add.add_mix c.line ha hb he hf]

theorem Vec.sum_scale (a : MagnitudeCut s) (h : ∀ i hi, z.get i hi = a * x.get i hi) :
    z.sum = a * x.sum := by
  have c := s.coeff
  have code : Four M s.R (fun x y _ _ => y = joinVal M s.g a.obj x) := by
    obtain ⟨P,p⟩ := M.cartesian s.R s.R
    obtain ⟨r,k⟩ := M.relate P P (push s.g (M.env a.obj))
      (fun u => ∃ x y, u 0 = M.ordered x y ∧ Ground.Mult M (u 2) (u 3) x y)
      (by unfold Ground.Mult; sets16410)
    change M.Rel P P r (fun i _ => ∃ x y, i = M.ordered x y ∧ Ground.Mult M s.g a.obj x y) at k
    refine ⟨r,fun i j d e hi hj hd he =>
      (k.2 _ _ (prod_hit p hi hj) (prod_hit p hd he)).trans ?_⟩
    constructor
    · rintro ⟨_,_,eq,t⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj eq
      exact ((c.times.read a.valid hi).mp t).symm
    exact fun e => ⟨_,_,rfl,(c.times.read a.valid hi).mpr e.symm⟩
  apply MagnitudeCut.unique
  refine four_totals c.add c.line x.read z.read x.read z.read code
    (c.times.zero_right c.line a.valid).symm ?_ (fun i hi => congrArg MagnitudeCut.obj (h i hi))
  intro i j _ _ l m _ _ hi _ _ _ hl _ _ _ u t
  rw [u,t,c.times.distribute c.add c.line a.valid hi hl]

theorem Vec.sum_mono (h : ∀ i hi, x.get i hi ≤ y.get i hi) : x.sum ≤ y.sum := by
  have c := s.coeff
  have code : Four M s.R (fun a b _ _ => M.sub b a) := by
    obtain ⟨P,p⟩ := M.cartesian s.R s.R
    obtain ⟨r,k⟩ := M.relate P P (M.env s.R)
      (fun u => ∃ a b, u 0 = M.ordered a b ∧ M.sub b a) (by sets16410)
    refine ⟨r,fun i j d e hi hj hd he =>
      (k.2 _ _ (prod_hit p hi hj) (prod_hit p hd he)).trans ?_⟩
    constructor
    · rintro ⟨_,_,eq,t⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj eq
      exact t
    exact fun t => ⟨_,_,rfl,t⟩
  refine four_totals c.add c.line x.read y.read x.read y.read code
    (fun _ e => e) ?_ h
  intro i j _ _ l m _ _ hi hj _ _ hl hm _ _ u t
  exact val_add (x := (⟨i,hi⟩ : MagnitudeCut s)) (y := ⟨j,hj⟩)
    (z := ⟨l,hl⟩) (w := ⟨m,hm⟩) u t

end IU1796.Lower
