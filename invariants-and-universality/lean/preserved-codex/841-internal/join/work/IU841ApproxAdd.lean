import IU841DigitSum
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

theorem approxAdd {w' t' y' z' : NatI h.zf → Money h.zf}
    (c : Coupled d (allY X) L m) (lm : IU842.law d.z d.w (allY X) m)
    (small : mass (zf842 h.zf) m X ≤ 1)
    (ff : fn (el X) d.num f) (fg : fn (el X) d.num g) (fs : fn (el X) d.num s)
    (point : ∀ x a b c, ap f x a → ap g x b → ap s x c → d.plus a b c ∧ le c d.I)
    (p : Layers h X L f n u) (q : Sums h.zf u v)
    (p' : Layers h X L g n w') (q' : Sums h.zf w' t')
    (p'' : Layers h X L s n y') (q'' : Sums h.zf y' z') :
    approx h n v + approx h n t' ≤ approx h n z' ∧
    approx h n z' ≤ approx h n v + approx h n t' + grid h n 1 := by
  obtain ⟨F,fF,eF⟩ := digitFunction h ff n
  obtain ⟨G,fG,eG⟩ := digitFunction h fg n
  obtain ⟨H,fH,eH⟩ := digitFunction h fs n
  obtain ⟨J,fJ,eJ⟩ := digitSumGraph h fF fG
  obtain ⟨j,k,cj⟩ := countsExist h.zf lm J
  have cf := digitCounts c lm ff eF p q
  have cg := digitCounts c lm fg eG p' q'
  have ch := digitCounts c lm fs eH p'' q''
  have carry := digitCarry h ff fg fs point n eF eG eH fF
  have bd : FitsIn h.zf F G (Dn h n) := by
    intro x a b xa xb
    obtain ⟨r,⟨nr,xr⟩,_⟩ := fH.2 _ (apTyped fF.1 xa).1
    obtain ⟨l,_,hi⟩ := carry _ a b ⟨r,nr⟩ xa xb xr
    exact l.trans hi
  have eq := countsAdd lm fF fG fJ _ bd eJ cf cg cj
  have bounds (x : M) (a b : NatI h.zf) (xa : ap J x a.val) (xb : ap H x b.val) :
      a ≤ b ∧ b ≤ a.next := by
    have xx := (apTyped fJ.1 xa).1
    obtain ⟨r,⟨nr,xr⟩,_⟩ := fF.2 _ xx
    obtain ⟨t,⟨nt,xt⟩,_⟩ := fG.2 _ xx
    have e : a = (⟨r,nr⟩ : NatI h.zf) + ⟨t,nt⟩ :=
      NN.ext (apUnique fJ xa (eJ _ _ _ xr xt))
    rw [e]
    obtain ⟨l,m',_⟩ := carry x ⟨r,nr⟩ ⟨t,nt⟩ b xr xt xb
    exact ⟨l,m'⟩
  unfold approx
  rw [← Mass.divAdd,eq]
  constructor
  · exact Mass.divMono _ (sumLe cj.sum q'' _ (fun i _ =>
      countCompare lm fJ fH cj ch i i (fun x a b xa xb ia =>
        lt_of_lt_of_le ia (bounds x a b xa xb).1)))
  have first : z' 1 ≤ 1 := by
    obtain ⟨A,aa⟩ := aboveExists h.zf X H d.z
    have e : (0 : NatI h.zf).next = 1 := by rw [← NN.addOne,zero_add]
    rw [← e,q''.next,q''.zero,zero_add,← ch.level 0 A aa]
    exact ((zf842 h.zf).massMono lm (fun _ a => ((aa _).mp a).1)
      (fun _ a => a)).trans small
  have upper := sumShift (h := h) cj.sum q'' 1 (Dn h n) (by
    intro i _
    apply countCompare lm fH fJ ch cj
    intro x b a xb xa ib
    rw [NN.addOne] at ib
    by_contra bad
    have ai := le_of_not_gt bad
    have lt : a < i.next := lt_of_le_of_lt ai (NN.nextGt _)
    exact (not_lt_of_ge ((bounds x a b xa xb).2.trans (NN.nextLe lt))) ib)
  have one : grid h 0 1 = 1 := by simpa only [denomZero] using gridUnit h 0
  have res := Mass.divMono (denomPos h n)
    (upper.trans (add_le_add (le_refl _) first))
  rw [Mass.divAdd,← one,dividedGrid h,add_zero] at res
  exact res
end
end IU841.Link
