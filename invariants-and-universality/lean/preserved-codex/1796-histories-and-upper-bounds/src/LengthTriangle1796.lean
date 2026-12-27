import LimitGraph1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G D : GroupCode M) {Q R d σ f g W U b x y z : M.obj}

structure CutNorm (Q R f d : M.obj) : Prop where
  line : CutLine M Q R
  add : RealOp M Q R f Radius.sum
  norm : M.Map d G.carrier R
  zero : M.app d G.id = Q
  symm : ∀ x, M.mem x G.carrier → M.app d (G.inverse x) = M.app d x
  triangle : ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
    M.sub (joinVal M f (M.app d x) (M.app d y)) (M.app d (G.prod x y))

theorem CutNorm.cut (h : CutNorm G Q R f d) (hx : M.mem x G.carrier) :
    UpperCut M Q (M.app d x) := (h.line _).mp (h.norm.2 _ hx).1

theorem CutNorm.sum (h : CutNorm G Q R f d) (hx : M.mem x G.carrier) (hy : M.mem y G.carrier)
    {a c r : Radius M} (k : a.sum c r) (p : M.mem (frac a) (M.app d x))
    (s : M.mem (frac c) (M.app d y)) : M.mem (frac r) (M.app d (G.prod x y)) := by
  obtain ⟨i,l,u⟩ := (h.cut G hx).round _ p
  obtain ⟨j,m,v⟩ := (h.cut G hy).round _ s
  obtain ⟨t,o⟩ := radius_sum_exists i j
  exact h.triangle _ _ hx hy _ ((h.add.2.2 _ _ (h.norm.2 _ hx).1 (h.norm.2 _ hy).1 r).mpr
    ⟨i,j,t,u,v,o,l.sum m o k⟩)

theorem LimitGraph.read (v : LimitGraph M R W U D.carrier d b) (u : MaxFIP M W U)
    (hx : M.mem x D.carrier) (r : Radius M) :
    M.mem (frac r) (M.app b x) ↔ ∃ a, Strict a r ∧
      Large M U (fun Y => M.mem (frac a) (M.app d (M.app x Y))) := by
  obtain ⟨l,_,j,h⟩ := v.2 _ hx
  rw [h]
  constructor
  · rintro ⟨a,k,B,t,m⟩
    exact ⟨a,k,B,t,fun Y i => by dsimp only; exact (j Y (u.sub t _ i)) ▸ m Y i⟩
  · rintro ⟨a,k,B,t,m⟩
    exact ⟨a,k,B,t,fun Y i => by dsimp only; exact (j Y (u.sub t _ i)).symm ▸ m Y i⟩

theorem LimitGraph.high (v : LimitGraph M R W U D.carrier d b) (u : MaxFIP M W U)
    (line : CutLine M Q R) (hx : M.mem x D.carrier) {r : Radius M} (h : M.mem (frac r) (M.app b x)) :
    Large M U (fun Y => M.mem (frac r) (M.app d (M.app x Y))) := by
  obtain ⟨l,m,j,t⟩ := v.2 _ hx
  obtain ⟨B,s,k⟩ := t.high u line m h
  exact ⟨B,s,fun Y i => by dsimp only; exact (j Y (u.sub s _ i)) ▸ k Y i⟩

theorem limit_norm (a : PowerAlgebra G D W) (u : MaxFIP M W U)
    (v : LimitGraph M R W U D.carrier d b) (h : CutNorm G Q R f d) : CutNorm D Q R f b := by
  have q := h.add.1
  have atX {x Y} (hx : M.mem x D.carrier) (hy : M.mem Y W) := ((a.map _ hx).2 _ hy).1
  have cut {x} (hx : M.mem x D.carrier) := (h.line _).mp (v.1.2 _ hx).1
  refine ⟨h.line,h.add,v.1,?_,?_,?_⟩
  · refine v.exact_value q h.line u D.unit_mem ((h.line _).mpr (zero_cut q)) ⟨W,u.top,?_⟩
    intro Y hy
    rw [a.unit _ hy,h.zero]
  · intro x hx
    have ix := inverse_mem D hx
    apply M.laws.ext
    intro t
    by_cases l : M.mem t Q
    · obtain ⟨r,rfl⟩ := (q _).mp l
      rw [v.read D u ix,v.read D u hx]
      apply exists_congr
      intro c
      apply and_congr_right
      intro _
      constructor
      · rintro ⟨B,s,k⟩
        refine ⟨B,s,fun Y hy => ?_⟩
        have i := k Y hy
        dsimp only at i
        rw [a.inv _ hx _ (u.sub s _ hy),h.symm _ (atX hx (u.sub s _ hy))] at i
        exact i
      · rintro ⟨B,s,k⟩
        refine ⟨B,s,fun Y hy => ?_⟩
        dsimp only
        rw [a.inv _ hx _ (u.sub s _ hy),h.symm _ (atX hx (u.sub s _ hy))]
        exact k Y hy
    · exact ⟨fun i => (l ((cut ix).sub _ i)).elim,fun i => (l ((cut hx).sub _ i)).elim⟩
  · intro x y hx hy t ht
    have p := (v.1.2 _ hx).1
    have s := (v.1.2 _ hy).1
    obtain ⟨r,rfl⟩ := (q _).mp (((h.line _).mp (h.add.closed p s)).sub _ ht)
    obtain ⟨i,j,k,e,l,c,w⟩ := (h.add.2.2 _ _ p s r).mp ht
    obtain ⟨B,z,o⟩ := (v.high D u h.line hx e).both (v.high D u h.line hy l) u
    refine (v.read D u (product_mem D hx hy) r).mpr ⟨k,w,B,z,?_⟩
    intro Y hy'
    have m := u.sub z _ hy'
    rw [a.mul _ _ hx hy _ m]
    exact h.sum G (atX hx m) (atX hy m) c (o _ hy').1 (o _ hy').2

end IU1796.History
