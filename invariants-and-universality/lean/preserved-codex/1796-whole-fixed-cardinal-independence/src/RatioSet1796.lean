import CutCounts1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {s : ScalarSystem M} {N J n i : M.obj} {x y z : MagnitudeCut s}

theorem Counts.add (h : Counts s N J) (a : M.mem x.obj J) (b : M.mem y.obj J) :
    M.mem (x+y).obj J := by
  obtain ⟨i,hi,t⟩ := (h.image _).mp a
  have e : h.get hi = x := MagnitudeCut.unique t
  have g := h.progression 1 y b (fun z hz => h.next (x := z) hz) i hi
  rwa [e,Lean.Grind.Semiring.mul_one] at g

theorem Counts.mul (h : Counts s N J) (a : M.mem x.obj J) (b : M.mem y.obj J) :
    M.mem (x*y).obj J := by
  obtain ⟨i,hi,t⟩ := (h.image _).mp a
  have e : h.get hi = x := MagnitudeCut.unique t
  have p := h.in_range M.laws.infinity.1.1
  rw [h.zero] at p
  have g := h.progression y 0 p (fun z hz => h.add (x := z) (y := y) hz b) i hi
  rwa [e,Lean.Grind.Semiring.add_zero] at g

theorem prod_ne_zero (a : x ≠ 0) (b : y ≠ 0) : x*y ≠ 0 := by
  intro e
  apply b
  exact val_unique (val_cancel_mul a (by rw [e,Lean.Grind.Semiring.mul_zero]; exact val_refl _))
    (val_zero _)

def Ratio (o : Curve s) (J : M.obj) (r : MagnitudeCut s) :=
  ∃ x : MagnitudeCut s, M.mem x.obj J ∧ x ≠ 0 ∧ x*x*r = o.atCut x

theorem ratio_set (o : Curve s) (J : M.obj) : ∃ A, M.sub A s.R ∧
    ∀ r : MagnitudeCut s, M.mem r.obj A ↔ Ratio o J r := by
  obtain ⟨A,t⟩ := M.cut s.R (push J (push s.R (push s.Q (push s.g (M.env o.P)))))
    (fun w => ∃ x a b, M.mem x (w 1) ∧ M.mem x (w 2) ∧ x ≠ w 3 ∧
      Ground.Mult M (w 4) x x a ∧ Ground.Mult M (w 4) a (w 0) b ∧ M.atPair (w 5) x b)
    (by unfold Ground.Mult; sets16410)
  change ∀ r, M.mem r A ↔ M.mem r s.R ∧ ∃ x a b, M.mem x J ∧ M.mem x s.R ∧ x ≠ s.Q ∧
    Ground.Mult M s.g x x a ∧ Ground.Mult M s.g a r b ∧ M.atPair o.P x b at t
  refine ⟨A,fun _ h => ((t _).mp h).1,?_⟩
  intro r
  rw [t,and_iff_right r.valid]
  constructor
  · rintro ⟨x,a,b,h,u,n,p,q,m⟩
    let v : MagnitudeCut s := ⟨x,u⟩
    rw [← (val_product v v).mp p] at q
    exact ⟨v,h,fun f => n (congrArg MagnitudeCut.obj f),
      MagnitudeCut.unique (((val_product (v*v) r).mp q).trans (map_at o.exponent.map m).symm)⟩
  rintro ⟨v,h,n,p⟩
  exact ⟨_,_,_,h,v.valid,fun e => n (MagnitudeCut.unique e),(val_product v v).mpr rfl,
    (val_product (v*v) r).mpr (congrArg MagnitudeCut.obj p),(o.exponent.map.2 _ v.valid).2⟩

theorem Ratio.mul {o : Curve s} (h : Counts s N J) (a : Ratio o J x) (b : Ratio o J y) :
    Ratio o J (x*y) := by
  obtain ⟨v,i,j,k⟩ := a
  obtain ⟨w,l,m,n⟩ := b
  exact ⟨v*w,h.mul (x := v) (y := w) i l,prod_ne_zero j m,by rw [o.mul,← k,← n]; grind⟩

end IU1796.Lower
