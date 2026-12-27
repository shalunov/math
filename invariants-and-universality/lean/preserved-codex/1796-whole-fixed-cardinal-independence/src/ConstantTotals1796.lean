import RatioGrowth1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {s : ScalarSystem M} {N J n i : M.obj} {x y z : MagnitudeCut s}

variable {W q : M.obj}

def UniformRow (v : Vec s W) (q n : M.obj) (a : MagnitudeCut s) :=
  ∀ i hi, (Passed M n q i → v.get i hi = a) ∧ (¬Passed M n q i → v.get i hi = 0)

theorem uniform_sum (h : Counts s N J) (hn : M.mem n M.omega) (m : M.Map q n W)
    (inj : M.InjOn q n) {v : Vec s W} (vals : UniformRow v q n x) :
    v.sum = h.get hn * x := by
  by_cases nx : x = 0
  · rw [nx,Lean.Grind.Semiring.mul_zero]
    apply v.sum_zero
    intro i hi
    exact (Classical.em (Passed M n q i)).elim (fun k => ((vals _ hi).1 k).trans nx) (vals _ hi).2
  have list : ListsSupport M W s.Q v.raw n q := by
    refine ⟨⟨m,inj⟩,?_⟩
    intro i hi
    exact ⟨fun u => byContradiction fun g => u ((v.get_eq hi).mp ((vals _ hi).2 g) ▸
      (v.map.2 _ hi).2),fun u k => nx (((vals _ hi).1 u).symm.trans
        ((v.get_eq hi).mpr (map_at v.map k)))⟩
  obtain ⟨b,p⟩ := accumulation s.coeff.line s.coeff.add m v.map
  have up : ∀ i, M.mem i M.omega → M.mem i (M.succ n) → ∀ a d, M.atPair N i a →
      M.atPair b i d → Ground.Mult M s.g a x.obj d := by
    refine M.induct (push (M.succ n) (push N (push b (push s.g (M.env x.obj)))))
      (fun w => M.mem (w 0) (w 1) → ∀ a d, M.atPair (w 2) (w 0) a →
        M.atPair (w 3) (w 0) d → Ground.Mult M (w 4) a (w 5) d)
      (by unfold Ground.Mult; sets16410) ?_ ?_
    · intro _ a d u t
      have e : h.get M.laws.infinity.1.1 * x = 0 := by rw [h.zero,Lean.Grind.Semiring.zero_mul]
      change M.atPair N M.empty a at u
      change M.atPair b M.empty d at t
      change Ground.Mult M s.g a x.obj d
      rw [← map_at h.map u,← map_at p.1 t,map_at p.1 p.2.1]
      exact (val_product (h.get M.laws.infinity.1.1) x).mpr (congrArg MagnitudeCut.obj e)
    intro i hi ih k a d u t
    have j := pred_lt hn k
    have eq := ih ((M.mem_succ _ _).mpr (.inl j)) _ _ (h.map.2 _ hi).2 (p.1.2 _ hi).2
    have prev := (val_product (h.get hi) x).mp eq
    have r := (vals _ (m.2 _ j).1).1 ⟨_,j,(m.2 _ j).2⟩
    change M.atPair N (M.succ i) a at u
    change M.atPair b (M.succ i) d at t
    change Ground.Mult M s.g a x.obj d
    rw [← map_at h.map u,← map_at p.1 t]
    apply (val_product (h.get (M.laws.infinity.1.2 _ hi)) x).mpr
    rw [h.succ hi,Lean.Grind.Semiring.right_distrib,MagnitudeCut.one_mul,
      p.step s.coeff.add m v.map j hi]
    exact congrArg₂ (joinVal M s.f) prev (congrArg MagnitudeCut.obj r.symm)
  have result := (val_product (h.get hn) x).mp (up n hn ((M.mem_succ _ _).mpr (.inr rfl))
    _ _ (h.map.2 _ hn).2 (p.1.2 _ hn).2)
  exact MagnitudeCut.unique ((v.sum_eq (p.1.2 _ hn).1
    ⟨n,q,b,hn,list,p,(p.1.2 _ hn).2⟩).trans result.symm)

end IU1796.Lower
