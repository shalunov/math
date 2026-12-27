import IU11122AtomTierRoster

set_option maxHeartbeats 8500000
set_option maxRecDepth 3200
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {S c η T I f E U W C n e q : V.obj} {m : N V}

/-- A single graph of lower cuts k/m, defined for every natural in V.
Indices beyond the tier bound are allowed to have weights above 1. -/
theorem tier_weight_graph (m : N V) (hm : 0 < m) :
    ∃ C W, V.Map W V.omega C ∧ ∀ k : N V, Weight k m (V.app W k.val) := by
  obtain ⟨C,cuts⟩ := all_cuts V
  obtain ⟨R,rel⟩ := V.relate V.omega C (V.env m.val)
    (fun s => ∀ q, V.mem q (s 1) ↔ Low V (s 0) (s 2) q)
    (D.every ((D.atom V 0 2).iff (dLow V 1 6 0)))
  change V.Rel V.omega C R (fun n w => ∀ q, V.mem q w ↔ Low V n m.val q) at rel
  obtain ⟨W,map,read⟩ := select rel (by
    intro n mn
    obtain ⟨w,wt⟩ := low_set (⟨n,mn⟩ : N V) m
    exact ⟨w,(cuts _).mpr (weight_cut hm wt),wt⟩)
  exact ⟨C,W,map,fun k => read _ k.num⟩

/-- At a disjoint arrival, the strict threshold in the new charge
contains every positive rational below 1/m. -/
theorem tier_mass_step (pr : Probability V.toSets S c η)
    (hm : 0 < m) (wt : ∀ k : N V, Weight k m (V.app W k.val))
    (me : V.Map E V.omega c) (ap : Apart V E) (pref : Prefixes V c E U)
    (k : N V) (heavy : V.mem (frac 1 m) (V.app η (V.app E k.val)))
    (ih : V.sub (V.app W k.val) (V.app η (V.app U k.val))) :
    V.sub (V.app W (V.succ k.val)) (V.app η (V.app U (V.succ k.val))) := by
  have mu := (pref.1.2 _ k.num).1
  have mv := (me.2 _ k.num).1
  have mt := (pref.1.2 _ (V.laws.infinity.1.2 _ k.num)).1
  have plus := pr.2.2.2.2.2.1 _ _ _ mu mv (pref.apart me ap k.num) (pref.2.2 _ k.num)
  have small : V.sub (V.app W (1 : N V).val) (V.app η (V.app E k.val)) := by
    intro q mq
    obtain ⟨pq,lt⟩ := (wt 1 q).mp mq
    exact (pr.2.2.1 _ mv).2.2 q _ pq heavy lt
  have ws := wt (k+1)
  rw [next_val] at ws
  exact add_mono (weight_cut hm (wt k)) (weight_cut hm (wt 1)) (weight_cut hm ws)
    (pr.2.2.1 _ mu) (pr.2.2.1 _ mv) (pr.2.2.1 _ mt)
    (weight_add hm (wt k) (wt 1) ws) plus ih small

end
end IU11122
