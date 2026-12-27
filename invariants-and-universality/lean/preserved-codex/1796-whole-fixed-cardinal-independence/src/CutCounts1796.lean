import RealCompletion1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {s : ScalarSystem M} {N J n i : M.obj} {x y z : MagnitudeCut s}

structure Counts (s : ScalarSystem M) (N J : M.obj) : Prop where
  map : M.Map N M.omega s.R
  start : M.app N M.empty = s.Q
  step : ∀ i, M.mem i M.omega → M.app N (M.succ i) = joinVal M s.f (M.app N i) s.w
  image : ∀ a, M.mem a J ↔ ∃ i, M.mem i M.omega ∧ M.app N i = a

theorem count_graph (s : ScalarSystem M) : ∃ N J, Counts s N J := by
  obtain ⟨C,c⟩ := M.relate s.R s.R (push s.f (M.env s.w))
    (fun w => Ground.Mult M (w 2) (w 0) (w 3) (w 1)) (by unfold Ground.Mult; sets16410)
  change M.Rel s.R s.R C (fun x y => Ground.Mult M s.f x s.w y) at c
  obtain ⟨f,m,v⟩ := ZFCModel.select c (fun x hx => ⟨_,s.coeff.add.closed hx s.coeff.one,
    (s.coeff.add.read hx s.coeff.one).mpr rfl⟩)
  obtain ⟨N,a,b⟩ := M.iterate m s.coeff.zero
  obtain ⟨J,_,e⟩ := range_map a
  exact ⟨N,J,a,map_at a b.1,fun i hi => (M.run_eval m a b i hi).trans
    ((s.coeff.add.read (a.2 _ hi).1 s.coeff.one).mp (v _ (a.2 _ hi).1)).symm,e⟩

def Counts.get (h : Counts s N J) (hi : M.mem i M.omega) : MagnitudeCut s :=
  ⟨M.app N i,(h.map.2 _ hi).1⟩

theorem Counts.zero (h : Counts s N J) : h.get M.laws.infinity.1.1 = 0 :=
  MagnitudeCut.unique h.start

theorem Counts.succ (h : Counts s N J) (hi : M.mem i M.omega) :
    h.get (M.laws.infinity.1.2 _ hi) = h.get hi + 1 := by
  apply MagnitudeCut.unique
  change M.app N (M.succ i) = joinVal M s.f (M.app N i) (1 : MagnitudeCut s).obj
  rw [MagnitudeCut.one_obj,h.step _ hi]

theorem Counts.in_range (h : Counts s N J) (hi : M.mem i M.omega) : M.mem (h.get hi).obj J :=
  (h.image _).mpr ⟨_,hi,rfl⟩

theorem Counts.next (h : Counts s N J) (a : M.mem x.obj J) : M.mem (x+1).obj J := by
  obtain ⟨i,hi,t⟩ := (h.image _).mp a
  have b : h.get hi = x := MagnitudeCut.unique t
  rw [← b,← h.succ]
  exact h.in_range _

theorem Counts.one (h : Counts s N J) : M.mem (1 : MagnitudeCut s).obj J := by
  have a := h.in_range M.laws.infinity.1.1
  rw [h.zero] at a
  have t := h.next (x := 0) a
  rwa [show (0 : MagnitudeCut s)+1 = 1 by grind] at t

theorem Counts.progression (h : Counts s N J) (a b : MagnitudeCut s)
    (start : M.mem b.obj J) (step : ∀ z : MagnitudeCut s, M.mem z.obj J → M.mem (z+a).obj J) :
    ∀ i, ∀ hi : M.mem i M.omega, M.mem (h.get hi*a+b).obj J := by
  let q (i : M.obj) := ∀ w u v, M.atPair N i w → Ground.Mult M s.g w a.obj u →
    Ground.Mult M s.f u b.obj v → M.mem v J
  have read (i) (hi : M.mem i M.omega) : q i ↔ M.mem (h.get hi*a+b).obj J := by
    refine ⟨fun t => t _ _ _ (h.map.2 _ hi).2 ((val_product (h.get hi) a).mpr rfl)
      ((val_plus (h.get hi*a) b).mpr rfl),?_⟩
    intro t w u v r e f
    rw [← map_at h.map r] at e
    rw [← (val_product (h.get hi) a).mp e] at f
    rw [← (val_plus (h.get hi*a) b).mp f]
    exact t
  have d : ∀ i, M.mem i M.omega → q i := by
    refine M.induct (push N (push s.g (push a.obj (push s.f (push b.obj (M.env J))))))
      (fun u => ∀ w r v, M.atPair (u 1) (u 0) w → Ground.Mult M (u 2) w (u 3) r →
        Ground.Mult M (u 4) r (u 5) v → M.mem v (u 6)) (by unfold Ground.Mult; sets16410) ?_ ?_
    · apply (read _ M.laws.infinity.1.1).mpr
      rw [h.zero,show (0 : MagnitudeCut s)*a+b = b by grind]
      exact start
    intro i hi t
    apply (read _ (M.laws.infinity.1.2 _ hi)).mpr
    rw [h.succ hi,show (h.get hi+1)*a+b = (h.get hi*a+b)+a by grind]
    exact step _ ((read i hi).mp t)
  exact fun _ hi => (read _ hi).mp (d _ hi)

end IU1796.Lower
