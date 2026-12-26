import IU841PulseSum
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}

open IU842 (mass)
variable {T A B : M}
variable {P p t U V W J R : M}
variable {F : M}


theorem gridShare (h : d.Inputs K) (i : NatI h.zf) :
    (1 : Money h.zf).divN (denomPos h i) = grid h i 1 := by
  have e : grid h 0 1 = 1 := by simpa only [denomZero] using gridUnit h 0
  rw [← e,dividedGrid h,add_zero]

theorem pulseOuter (h : d.Inputs K) (ll : d.raw L)
    (ff : fn (el d.C) d.num f) (nx : d.num x) (xi : le x d.I)
    (ps : Pulse d f A x) (ay : ap L A y) (i : NatI h.zf) (yi : matchCut d y (grid h i 1).val)
    (vr : Value d d.C L f r) {a b : Money h.zf} (xb : matchCut d x b.val)
    (ra : matchCut d r a.val) : a = b.divN (denomPos h i) := by
  have fb : fits h nx.1 b := ((matchIff h).mp xb).choose_spec.2
  have approx' (n : NatI h.zf) (u v : NatI h.zf → Money h.zf)
      (p : Layers h d.C L f n u) (q : Sums h.zf u v) :
      approx h n v = (low h nx.1 n).divN (denomPos h i) := by
    rw [pulseApprox ll ff nx xi ps ay yi p q (repeatedGrid h i 1)]
    rw [one_mul,low,dividedGrid,dividedGrid,add_comm]
  apply le_antisymm
  · apply valueLe h ll vr ra
    intro n u v p q
    rw [approx' _ _ _ p q]
    exact Mass.divMono _ (fb n).1
  · apply NN.squeeze
    intro n
    obtain ⟨u,p⟩ := layers h ll f n
    obtain ⟨v,q⟩ := sumsExist h.zf p.trace
    have hi := Mass.divMono (denomPos h i) (fb n).2.le
    rw [highEq,Mass.divAdd,← approx' _ _ _ p q,dividedGrid] at hi
    apply hi.trans
    refine add_le_add (approxLe p q vr ra) ?_
    apply Mass.realLe
    change 1 * n.next ≤ 1 * Dn h (i+n)
    rw [one_mul,one_mul]
    exact NN.nextLe (lt_of_le_of_lt (le_add_of_nonneg_left (NN.nonneg i)) (denomLarge h _))

theorem pulseInner (h : d.Inputs K) (ll : d.raw L)
    (ff : fn (el d.C) d.num f) (nx : d.num x) (xi : le x d.I)
    (ps : Pulse d f A x) (ay : ap L A y) (i : NatI h.zf) (ix : matchCut d x (grid h i 1).val)
    (vr : Value d d.C L f r) {a b : Money h.zf} (yb : matchCut d y b.val)
    (ra : matchCut d r a.val) : a = b.divN (denomPos h i) := by
  have fx : fits h nx.1 (grid h i 1) := ((matchIff h).mp ix).choose_spec.2
  obtain ⟨w,sw⟩ := sumsExist h.zf (trackedConst h.zf b)
  obtain ⟨m,mono,_,ev⟩ := mesh h ll ff
  have exactAt (n : NatI h.zf) : m (i+n) = b.divN (denomPos h i) := by
    obtain ⟨u,p⟩ := layers h ll f (i+n)
    obtain ⟨v,q⟩ := sumsExist h.zf p.trace
    have unit : grid h (i+n) (Dn h n) = grid h i 1 := by
      rw [← dividedGrid,gridUnit,gridShare]
    have digEq := floorUnique h (grid h i 1) (i+n) (dig h.zf nx.1 (i+n)) (Dn h n)
      (fx _) ⟨unit.le,unit ▸ (gridLt h (i+n) _ _).mpr (NN.nextGt _)⟩
    have val : (w (Dn h n)).divN (denomPos h n) = b := averageConst (h := h) sw n
    rw [ev _ _ _ p q,pulseApprox ll ff nx xi ps ay yb p q sw,digEq,successiveDiv,val]
  apply le_antisymm
  · apply valueLe h ll vr ra
    intro n u v p q
    rw [← ev _ _ _ p q,← exactAt n]
    exact mono (le_add_of_nonneg_left (NN.nonneg i))
  · obtain ⟨u,p⟩ := layers h ll f (i+0)
    obtain ⟨v,q⟩ := sumsExist h.zf p.trace
    rw [← exactAt 0,ev _ _ _ p q]
    exact approxLe p q vr ra
end
end IU841.Link
