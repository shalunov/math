import IU841Mesh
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

variable {w z : NatI h.zf → Money h.zf} {t : M}

theorem sumShift (s : Sums h.zf u v) (t : Sums h.zf w z)
    (k n : NatI h.zf) (shift : ∀ i, i < n → w (i+k) ≤ u i) :
    z n ≤ v n + z k := by
  have : Nonempty M := ⟨d.z⟩
  have tr := trackedReindex h.zf t.tr (fun i => i+k)
    (fun i j => IU842.nsum d.z d.w i k.val j) (by fm)
    (fun i _ => ⟨fun r => (zf842 h.zf).sumUnique r (NN.add i k),fun e => e.symm ▸ NN.add i k⟩)
  apply (t.mono (le_add_of_nonneg_right (NN.nonneg k))).trans
  apply trackBound h.zf tr (trackedAdd h.zf s.tr (trackedConst h.zf (z k))) n
  · rw [zero_add,s.zero,zero_add]
  · intro i hi ih
    rw [NN.nextAdd,t.next,s.next,add_right_comm (v i)]
    exact add_le_add ih (shift _ hi)

theorem approxShift (pl : d.prob X L)
    (s : Sums h.zf u v) (q : Layers h X L g n w) (t : Sums h.zf w z)
    (k : NatI h.zf) (shift : ∀ i, i < Dn h n → w (i+k) ≤ u i) :
    approx h n z ≤ approx h n v + grid h n k := by
  have unit : grid h 0 1 = 1 := by simpa only [denomZero] using gridUnit h 0
  have zk := sumLe t (repeatedGrid h 0 1) k (by
    intro i _
    obtain ⟨_,⟨_,_,ax⟩,mx⟩ := q.value i
    rw [unit]
    exact (matchOrder h mx (matchOne h Mass.isOne)).mp
      (lawMono h (allNamed h.zf X) ((zf842 h.zf).fullField X) pl.1 ax pl.2
        (apTyped pl.1.1.1 ax).1))
  rw [one_mul] at zk
  have b := Mass.divMono (denomPos h n)
    ((sumShift (h := h) s t k _ shift).trans (add_le_add le_rfl zk))
  rw [Mass.divAdd,dividedGrid h,add_zero] at b
  exact b

theorem digitGap (h : d.Inputs K) (nx : d.num x) (ny : d.num y) (nt : d.num t)
    (e : d.within x y t) (n : NatI h.zf) :
    dig h.zf nx.1 n ≤ dig h.zf ny.1 n ∧
    dig h.zf ny.1 n ≤ dig h.zf nx.1 n + (dig h.zf nt.1 n).next := by
  obtain ⟨a,p,le⟩ := e
  let j := dig h.zf nx.1 n
  let k := dig h.zf p.2.1.1 n
  let l := dig h.zf ny.1 n
  have kt : k ≤ dig h.zf nt.1 n := le _ _ _ (digitAt h.zf p.2.1.1 n) (digitAt h.zf nt.1 n)
  obtain ⟨r,ar,er⟩ := p.2.2.2 _ _ _ _ (digitAt h.zf nx.1 n)
    (digitAt h.zf p.2.1.1 n) (digitAt h.zf ny.1 n)
  obtain rfl := addUnique h.zf ar (addVal h.zf j k)
  have eq : j+k = l ∨ (j+k).next = l := er.imp (fun e => NN.ext e) (fun s => nextEq h.zf s)
  have lo : j ≤ j+k := le_add_of_nonneg_right (NN.nonneg _)
  have hi : (j+k).next ≤ j+(dig h.zf nt.1 n).next := by
    rw [NN.addNext,← NN.addOne,← NN.addOne]
    exact add_le_add (add_le_add le_rfl kt) le_rfl
  exact eq.elim (fun e => ⟨lo.trans e.le,e.ge.trans ((NN.nextGt _).le.trans hi)⟩)
    (fun e => ⟨lo.trans ((NN.nextGt _).le.trans e.le),e.ge.trans hi⟩)

theorem approxGap (pl : d.prob X L) (ff : fn (el X) d.num f) (fg : fn (el X) d.num g)
    (p : Layers h X L f n u) (s : Sums h.zf u v) (q : Layers h X L g n w)
    (r : Sums h.zf w z) (nt : d.num t)
    (point : ∀ x a b, ap f x a → ap g x b → d.within a b t) :
    approx h n v ≤ approx h n z ∧ approx h n z ≤ approx h n v + high h nt.1 n := by
  constructor
  · apply Mass.divMono
    apply sumLe s r
    intro i _
    apply layerSub pl.1 p q
    intro x e
    obtain ⟨a,⟨na,xa⟩,_⟩ := ff.2 x e.1
    obtain ⟨b,⟨nb,xb⟩,_⟩ := fg.2 x e.1
    exact (layerIff h fg _ _ xb).mpr (lt_of_lt_of_le ((layerIff h ff _ _ xa).mp e)
      (digitGap h na nb nt (point _ _ _ xa xb) n).1)
  · apply approxShift pl s q r
    intro i _
    apply layerSub pl.1 q p
    intro x e
    obtain ⟨a,⟨na,xa⟩,_⟩ := ff.2 x e.1
    obtain ⟨b,⟨nb,xb⟩,_⟩ := fg.2 x e.1
    apply (layerIff h ff _ _ xa).mpr
    exact lt_of_add_lt_add_right (lt_of_lt_of_le ((layerIff h fg _ _ xb).mp e)
      (digitGap h na nb nt (point _ _ _ xa xb) n).2)
end
end IU841.Link
