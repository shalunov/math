import FiniteVectors1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {W r : M.obj}

theorem Vec.build (x y : Vec s W) (op : MagnitudeCut s → MagnitudeCut s → MagnitudeCut s)
    (zero : op 0 0 = 0) {P : M.obj → M.obj → Prop} (h : M.Rel W s.R r P)
    (ok : ∀ i hi, P i (op (x.get i hi) (y.get i hi)).obj)
    (eq : ∀ i hi z, M.mem z s.R → P i z → z = (op (x.get i hi) (y.get i hi)).obj) :
    ∃ u : Vec s W, ∀ i hi, u.get i hi = op (x.get i hi) (y.get i hi) := by
  obtain ⟨u,m,v⟩ := ZFCModel.select h (fun _ hi => ⟨_,(op (x.get _ hi) (y.get _ hi)).valid,ok _ hi⟩)
  have t (i) (hi : M.mem i W) := eq i hi _ (m.2 _ hi).1 (v _ hi)
  obtain ⟨A,ha,j⟩ := x.fin
  obtain ⟨B,hb,k⟩ := y.fin
  refine ⟨⟨u,m,_,finite_union ha hb,?_⟩,fun i hi => MagnitudeCut.unique (t i hi)⟩
  intro i hi no
  rw [t _ hi,(x.get_eq hi).mpr (j i hi (fun b => no ((pair_union _ _ _ _).mpr (.inl b)))),
    (y.get_eq hi).mpr (k i hi (fun b => no ((pair_union _ _ _ _).mpr (.inr b)))),zero]
  rfl

theorem Vec.binary (x y : Vec s W) (op : MagnitudeCut s → MagnitudeCut s → MagnitudeCut s)
    (zero : op 0 0 = 0) (f : M.obj)
    (read : ∀ a b : MagnitudeCut s, ∀ c, Ground.Mult M f a.obj b.obj c ↔ (op a b).obj = c) :
    ∃ u : Vec s W, ∀ i hi, u.get i hi = op (x.get i hi) (y.get i hi) := by
  obtain ⟨r,h⟩ := M.relate W s.R (push x.raw (push y.raw (M.env f)))
    (fun v => ∃ a b, M.atPair (v 2) (v 0) a ∧ M.atPair (v 3) (v 0) b ∧ Ground.Mult M (v 4) a b (v 1))
    (by unfold Ground.Mult; sets16410)
  change M.Rel W s.R r (fun i z => ∃ a b, M.atPair x.raw i a ∧ M.atPair y.raw i b ∧
    Ground.Mult M f a b z) at h
  apply x.build y op zero h
  · exact fun i hi => ⟨_,_,(x.map.2 _ hi).2,(y.map.2 _ hi).2,
      (read (x.get _ hi) (y.get _ hi) _).mpr rfl⟩
  rintro i hi z _ ⟨a,b,l,k,p⟩
  rw [← map_at x.map l,← map_at y.map k] at p
  exact ((read (x.get _ hi) (y.get _ hi) _).mp p).symm

theorem Vec.plus (x y : Vec s W) :
    ∃ u : Vec s W, ∀ i hi, u.get i hi = x.get i hi + y.get i hi :=
  x.binary y (· + ·) (by grind) s.f (fun a b _ => val_plus a b)

theorem Vec.times (x y : Vec s W) :
    ∃ u : Vec s W, ∀ i hi, u.get i hi = x.get i hi * y.get i hi :=
  x.binary y (· * ·) (by grind) s.g (fun a b _ => val_product a b)

theorem Vec.stretch (x : Vec s W) (a : MagnitudeCut s) :
    ∃ u : Vec s W, ∀ i hi, u.get i hi = a * x.get i hi := by
  obtain ⟨r,h⟩ := M.relate W s.R (push x.raw (push a.obj (M.env s.g)))
    (fun v => ∃ b, M.atPair (v 2) (v 0) b ∧ Ground.Mult M (v 4) (v 3) b (v 1))
    (by unfold Ground.Mult; sets16410)
  change M.Rel W s.R r (fun i z => ∃ b, M.atPair x.raw i b ∧ Ground.Mult M s.g a.obj b z) at h
  apply x.build x (fun u _ => a*u) (by grind) h
  · exact fun _ hi => ⟨_,(x.map.2 _ hi).2,(val_product a (x.get _ hi)).mpr rfl⟩
  rintro i hi z _ ⟨b,l,p⟩
  rw [← map_at x.map l] at p
  exact ((val_product a (x.get _ hi)).mp p).symm

theorem Vec.raise (x : Vec s W) (o : Curve s) :
    ∃ u : Vec s W, ∀ i hi, u.get i hi = o.atCut (x.get i hi) := by
  obtain ⟨y,m,e⟩ := precompose x.map o.exponent.map
  obtain ⟨A,p,h⟩ := x.fin
  refine ⟨⟨y,m,A,p,?_⟩,fun i hi => MagnitudeCut.unique (e _ hi)⟩
  intro i hi b
  rw [e _ hi,h _ hi b,o.exponent.zero]

end IU1796.Lower
