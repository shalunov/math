import GeometricChord1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {a b x y t : MagnitudeCut s} (o : Curve s)

def GapFormula (M : ZFCModel.{0}) (R f g P a b A B I J t : M.obj) :=
  ∃ x y l1 l2 l3 h1 h2 h3 l h v, M.mem x R ∧ M.sub x a ∧ M.sub b x ∧
    M.atPair P x y ∧ Mult M g a y l1 ∧ Mult M f l1 I l2 ∧ Mult M g x B l3 ∧ Mult M f l2 l3 l ∧
    Mult M g b y h1 ∧ Mult M f h1 J h2 ∧ Mult M g x A h3 ∧ Mult M f h2 h3 h ∧
    Mult M f l t v ∧ M.sub h v

theorem val_plus (x y : MagnitudeCut s) {v} :
    Mult M s.f x.obj y.obj v ↔ (x+y).obj = v := s.coeff.add.read x.valid y.valid

theorem val_product (x y : MagnitudeCut s) {v} :
    Mult M s.g x.obj y.obj v ↔ (x*y).obj = v := s.coeff.times.read x.valid y.valid

theorem Curve.gap_iff (a b t : MagnitudeCut s) :
    GapFormula M s.R s.f s.g o.P a.obj b.obj (o.atCut a).obj (o.atCut b).obj
      (b*o.atCut a).obj (a*o.atCut b).obj t.obj ↔ o.error a b t := by
  constructor
  · rintro ⟨x,y,l1,l2,l3,h1,h2,h3,l,h,v,k,le,ge,q,r1,r2,r3,r4,u1,u2,u3,u4,w,d⟩
    let z : MagnitudeCut s := ⟨x,k⟩
    have e : (o.atCut z).obj = y := map_at o.exponent.map q
    subst y
    obtain rfl := (val_product a (o.atCut z)).mp r1
    obtain rfl := (val_plus _ _).mp r2
    obtain rfl := (val_product z _).mp r3
    obtain rfl := (val_plus _ _).mp r4
    obtain rfl := (val_product b (o.atCut z)).mp u1
    obtain rfl := (val_plus _ _).mp u2
    obtain rfl := (val_product z _).mp u3
    obtain rfl := (val_plus _ _).mp u4
    obtain rfl := (val_plus _ _).mp w
    exact ⟨z,le,ge,d⟩
  rintro ⟨x,h,k,d⟩
  exact ⟨x.obj,(o.atCut x).obj,_,_,_,_,_,_,_,_,_,x.valid,h,k,
    (o.exponent.map.2 _ x.valid).2,(val_product a _).mpr rfl,(val_plus _ _).mpr rfl,
    (val_product x _).mpr rfl,(val_plus _ _).mpr rfl,(val_product b _).mpr rfl,
    (val_plus _ _).mpr rfl,(val_product x _).mpr rfl,(val_plus _ _).mpr rfl,
    (val_plus _ _).mpr rfl,d⟩

theorem Curve.max_error (a b : MagnitudeCut s) :
    ∃ z, (∀ t, o.error a b t → t ≤ z) ∧
      ∀ u, (∀ t, o.error a b t → t ≤ u) → z ≤ u := by
  obtain ⟨A,h⟩ := M.cut s.R (push s.R (push s.f (push s.g (push o.P (push a.obj
    (push b.obj (push (o.atCut a).obj (push (o.atCut b).obj
    (push (b*o.atCut a).obj (M.env (a*o.atCut b).obj))))))))))
    (fun v => GapFormula M (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 0))
    (by unfold GapFormula Mult; sets16410)
  have sub : M.sub A s.R := fun _ m => ((h _).mp m).1
  have eq (v : MagnitudeCut s) : M.mem v.obj A ↔ o.error a b v :=
    (h _).trans ((and_iff_right v.valid).trans (o.gap_iff a b v))
  have k (t : MagnitudeCut s) (ht : M.mem t.obj A) : t ≤ o.high a b b := by
    obtain ⟨x,_,l,j⟩ := (eq t).mp ht
    have r : t ≤ o.low a b x + t := by rw [Lean.Grind.Semiring.add_comm]; exact val_left _ _
    exact val_trans r (val_trans j (val_add
      (val_add (val_mul b (o.mono l)) (val_refl _)) (val_right _ l)))
  obtain ⟨z,p⟩ := cut_sup s.coeff.add.1 ((s.coeff.line _).mp (o.high a b b).valid)
    (A := A) (fun _ i => (s.coeff.line _).mp (sub _ i))
    (fun i m => k ⟨i,sub _ m⟩ m)
  exact ⟨⟨z,(s.coeff.line _).mpr p.1⟩,fun t l => p.2.1 _ ((eq t).mpr l),
    fun u r => p.2.2 _ ((s.coeff.line _).mp u.valid)
      (fun i m => r ⟨i,sub _ m⟩ ((eq _).mp m))⟩

end IU1796.History
