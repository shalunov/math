import IU841Removal
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

theorem denomAdd (h : d.Inputs K) (n i : NatI h.zf) :
    Dn h (n+i) = Dn h n * Dn h i := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  refine internalInd h.zf (fun j => Dn h (n+j) = Dn h n * Dn h j)
    (fun j => ∀ k t s, IU842.nsum d.z d.w n.val j k → IU842.G d.I k t →
      IU842.G d.I j s → IU842.nprod d.w (Dn h n).val s t) (by fm) ?_ ?_ ?_ i
  · intro j
    constructor
    · intro eq k t s nk kt js
      rw [z.sumUnique nk (NN.add n j)] at kt
      rw [apUnique h.unitCode.1.1 kt (digitAt h.zf _ (n+j)),
        apUnique h.unitCode.1.1 js (digitAt h.zf _ j)]
      change IU842.nprod d.w (Dn h n).val (Dn h j).val (Dn h (n+j)).val
      rw [eq]
      exact NN.mul _ _
    · intro p
      exact NN.ext (z.prodUnique (p _ _ _ (NN.add n j)
        (digitAt h.zf _ (n+j)) (digitAt h.zf _ j)) (NN.mul _ _))
  · rw [add_zero,denomZero,mul_one]
  · intro j eq
    rw [NN.addNext,denomStep,denomStep,eq,mul_add]

theorem dividedGrid (h : d.Inputs K) (n i k : NatI h.zf) :
    (grid h i k).divN (denomPos h n) = grid h (n+i) k := by
  have z := zf842 h.zf
  have eq (p : Frac h.zf) : p.below ((grid h i k).divN (denomPos h n)).val ↔
      p.below (grid h (n+i) k).val := by
    unfold grid
    rw [Mass.readDiv,Mass.rational,Mass.rational]
    change Dn h n * p.n * Dn h i < k*p.d ↔ p.n * Dn h (n+i) < k*p.d
    rw [mul_comm (Dn h n) p.n,mul_assoc,denomAdd]
  exact le_antisymm (z.compareCuts ((grid h i k).divN (denomPos h n)).ok (grid h (n+i) k).ok (fun _ => (eq _).mp))
    (z.compareCuts (grid h (n+i) k).ok ((grid h i k).divN (denomPos h n)).ok (fun _ => (eq _).mpr))

theorem divStrict (h : d.ZF) {a b : Money h} {n : NatI h}
    (pn : 0 < n) (lt : a < b) : a.divN pn < b.divN pn := by
  obtain ⟨c,e⟩ := cashSub h a b lt.le
  have nz : c ≠ 0 := fun eq => lt.ne (by rw [← e,eq,add_zero])
  rw [← e,Mass.divAdd]
  exact lt_add_of_pos_right _ (lt_of_le_of_ne (Mass.nn _)
    (fun eq => nz ((Mass.divZeroIff _ pn).mp eq.symm)))

theorem divShift (h : d.Inputs K) (n : NatI h.zf) (a : Money h.zf)
    (mx : matchCut d x a.val) (my : matchCut d y (a.divN (denomPos h n)).val)
    (i j t : M) (e : d.na n.val i j) (it : ap x i t) : ap y j t := by
  let l : NatI h.zf := ⟨i,e.2.1⟩
  let k : NatI h.zf := ⟨t,(apTyped (fn842.mp mx.1).1 it).2⟩
  have l' := (floorIff h a l k).mp (mx.2.2 i t it)
  have e' := addUnique h.zf e (addVal h.zf n l)
  rw [e']
  obtain ⟨s,rs⟩ := my.1.val (n+l).nat
  let u : NatI h.zf := ⟨s,(my.1.typed rs).2⟩
  have u' := (floorIff h (a.divN (denomPos h n)) (n+l) u).mp (my.2.2 _ _ rs)
  have eq : u = k := floorUnique h _ _ u k u' (by
    rw [← dividedGrid,← dividedGrid]
    exact ⟨Mass.divMono _ l'.1,divStrict h.zf _ l'.2⟩)
  exact (show s = t from congrArg NN.val eq) ▸ rs

theorem scaleMono (h : d.Inputs K) (n A B X Y : M) (nn : d.N n)
    (la : d.finite A) (lb : d.finite B) (lx : d.finite X) (ly : d.finite Y)
    (sx : d.shrunk n A X) (sy : d.shrunk n B Y) (ab : below A B) : below X Y := by
  intro t x y tx ty
  obtain ⟨a,na,ta⟩ := la.val (apTyped lx.1.1 tx).1
  obtain ⟨b,nb,tb⟩ := lb.val (apTyped ly.1.1 ty).1
  have nx := (apTyped lx.1.1 tx).2
  have ny := (apTyped ly.1.1 ty).2
  obtain ⟨u,fu⟩ := realize h nx
  obtain ⟨v,fv⟩ := realize h ny
  apply (valLe h fu fv).mpr
  apply fitsLe h fu
  intro i
  let l : NatI h.zf := ⟨n,nn⟩
  have ij : i ≤ l+i := le_add_of_nonneg_left (NN.nonneg _)
  apply (lowMono h nx ij).trans
  apply le_trans _ (fv (l+i)).1
  unfold low
  rw [gridLe]
  have p := digitAt h.zf na.1 i
  have q := digitAt h.zf nb.1 i
  rw [valueAt h.zf nx.1 (k := dig h.zf na.1 i)
      (sx _ _ _ ta tx _ _ _ (addVal h.zf l i) p),
    valueAt h.zf ny.1 (k := dig h.zf nb.1 i)
      (sy _ _ _ tb ty _ _ _ (addVal h.zf l i) q)]
  exact ab _ _ _ ta tb _ _ _ p q
end
end IU841.Link
