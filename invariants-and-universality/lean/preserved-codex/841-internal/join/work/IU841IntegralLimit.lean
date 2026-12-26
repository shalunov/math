import IU841Vanishing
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


theorem missesShift {w : NatI h.zf → Money h.zf} (c : Coupled d (allY X) L m)
    (lm : IU842.law d.z d.w (allY X) m) (ff : fn (el X) d.num f)
    (fg : fn (el X) d.num g) (p : Layers h X L f n u) (q : Layers h X L g n w)
    (aa : Miss X f g n.val A) (i : NatI h.zf) :
    w (i+1) ≤ u i + mass (zf842 h.zf) m A := by
  have z := zf842 h.zf
  obtain ⟨D,dd⟩ := h.layerSet X f n.val i.val
  obtain ⟨B,bb⟩ := h.layerSet X g n.val (i+1).val
  obtain ⟨U,uu⟩ := z.union D A
  rw [← p.mass c lm i dd,← q.mass c lm _ bb]
  have dx : sub D X := fun _ e => ((dd _).mp e).1
  have ax : sub A X := fun _ e => ((aa _).mp e).1
  have ux : sub U X := fun _ e => ((uu _).mp e).elim (dx _) (ax _)
  apply le_trans _ (z.massUnionLe lm dx ax uu)
  apply z.massMono lm _ ux
  intro x xb
  have b := (bb _).mp xb
  have xx := b.1
  obtain ⟨t,⟨nt,xt⟩,_⟩ := ff.2 _ xx
  obtain ⟨s,⟨ns,xs⟩,_⟩ := fg.2 _ xx
  apply (uu _).mpr
  rcases lt_or_ge i (dig h.zf nt.1 n) with e|e
  · exact .inl ((dd _).mpr ((layerIff h ff _ _ xt).mpr e))
  · refine .inr ((aa _).mpr ⟨xx,(shortIff h ff fg xt xs n).mpr ?_⟩)
    rw [← NN.addOne]
    exact lt_of_le_of_lt (add_le_add e le_rfl) ((layerIff h fg _ _ xs).mp b)

theorem integralLimit (h : d.Inputs K) (l : d.law (allY X) L)
    (small : ∀ t, ap L X t → le t d.I)
    (seq : Rises h X T g) (vx : Value d X L g x)
    {a b : Money h.zf} (ax : matchCut d x a.val)
    (upper : ∀ i f, ap T i f → ∃ y, ∃ c : Money h.zf, Value d X L f y ∧
      matchCut d y c.val ∧ c ≤ b) : a ≤ b := by
  have z := zf842 h.zf
  obtain ⟨m,cm⟩ := toCuts h (allNamed h.zf X) l.1
  have lm := (cm.law h (z.fullField X)).mp l
  obtain ⟨t,⟨_,xt⟩,_⟩ := l.1.2 X (subRefl X)
  have sm : mass z m X ≤ 1 :=
    (matchOrder h (cutMassAt h cm lm xt) (matchOne h Mass.isOne)).mp (small _ xt)
  apply valueLeLate h l seq.fg vx ax
  intro j n u v jn p q
  apply vanishMiss seq n lm
  intro i f A ti aa
  obtain ⟨y,c,vy,cy,cb⟩ := upper i f ti
  obtain ⟨w,pf⟩ := layers h l f n
  obtain ⟨r,qf⟩ := sumsExist h.zf pf.trace
  obtain ⟨s,qs⟩ := sumsExist h.zf (trackedConst h.zf (mass z m A))
  have step := sumShift (h := h) (sumsAdd (h := h) qf qs) q 1 (Dn h n)
    (fun k _ => missesShift cm lm (apTyped seq.steps.1 ti).2 seq.fg pf p aa k)
  have first : v 1 ≤ 1 := by
    obtain ⟨D,dd⟩ := h.layerSet X g n.val d.z
    have e : (0 : NatI h.zf).next = 1 := by rw [← NN.addOne,zero_add]
    rw [← e,q.next,q.zero,zero_add,← p.mass cm lm 0 dd]
    exact (z.massMono lm (fun _ a => ((dd _).mp a).1) (subRefl X)).trans sm
  have one : grid h 0 1 = 1 := by simpa only [denomZero] using gridUnit h 0
  have bound := Mass.divMono (denomPos h n) (step.trans (add_le_add le_rfl first))
  rw [Mass.divAdd,Mass.divAdd,← one,dividedGrid h,add_zero] at bound
  apply bound.trans
  rw [add_right_comm b]
  refine add_le_add (add_le_add ((approxLe pf qf vy cy).trans cb)
    (averageConst (h := h) qs n).le) ?_
  apply Mass.realLe
  change 1 * j.next ≤ 1 * Dn h n
  rw [one_mul,one_mul]
  exact NN.nextLe (lt_of_le_of_lt jn (denomLarge h n))
end
end IU841.Link
