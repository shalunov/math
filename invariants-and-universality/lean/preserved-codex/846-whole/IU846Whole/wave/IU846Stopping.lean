import IU846Certificates

/-! The conditional dyadic stopping rule. At level n the ticket of
index i has principal 2^(-i-1), enough to cross on length n+i+1. The
open code admits all witnessed crossings. Taking the first crossing is
a sectionwise operation used only for the estimate. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU842 (Coord D NN)
namespace IU846.Machine
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K n k m e t x s w v r g a b J H i j : M} {z : d.ZF}

def lengthAt (J n i k : M) := ∃ p, IU842.op n i p ∧ IU842.G J p k

def atDepth (d : Data M) (k s : M) :=
  IU842.fn s (IU842.members k) (IU842.members d.b)

def reached (z : d.ZF) (J n t x i : M) :=
  ∃ k s, lengthAt J n i k ∧ atDepth d k s ∧ sub s x ∧ paid z t i s

def stopped (z : d.ZF) (J n t x i : M) :=
  reached z J n t x i ∧ ∀ j, E j i → ¬ reached z J n t x j

def trigger (z : d.ZF) (J n s v : M) :=
  ∃ i k, d.N i ∧ lengthAt J n i k ∧ atDepth d k s ∧ certificate z i s v

theorem certForm {α : Type} {e s v : (α → M) → M} (z : d.ZF)
    (ce : Coord e) (cs : Coord s) (cv : Coord v) :
    D (fun u => certificate z (e u) (s u) (v u)) := by
  have : Nonempty M := ⟨d.z⟩
  tfm <;> first | (cases ce <;> solveCoords) | (cases cs <;> solveCoords) |
    (cases cv <;> solveCoords)

theorem reachForm {α : Type} (z : d.ZF) (J n t : M) {x i : (α → M) → M}
    (cx : Coord x) (ci : Coord i) : D (fun u => reached z J n t (x u) (i u)) := by
  have : Nonempty M := ⟨d.z⟩
  tfm <;> first | (cases cx <;> solveCoords) | (cases ci <;> solveCoords)

theorem stopForm {α : Type} (z : d.ZF) (J n t : M) {x i : (α → M) → M}
    (cx : Coord x) (ci : Coord i) : D (fun u => stopped z J n t (x u) (i u)) := by
  have : Nonempty M := ⟨d.z⟩
  apply D.and (reachForm z J n t cx ci)
  apply D.all
  apply D.imp
  · cases ci <;> fm
  apply D.not
  cases cx <;> apply reachForm <;> solveCoords

theorem firstCrossing (z : d.ZF) (ni : d.N i) (p : reached z J n t x i) :
    ∃ j, d.N j ∧ stopped z J n t x j :=
  (zf842 z).subsetLeast _ (reachForm z J n t (Coord.par x) (Coord.arg _)) ⟨i,ni,p⟩

theorem depth (h : d.Inputs K) (sj : d.shift J) (N I : NatI h.zf)
    (p : lengthAt J N.val I.val k) : k = (N+I).next.val := by
  obtain ⟨v,op,vk⟩ := p
  obtain ⟨u,_,_,⟨l,sl,lu⟩,read⟩ := sj N.val N.nat I.val I.nat
  obtain rfl := addUnique h.zf sl (addVal h.zf N I)
  exact ((read _ op k).mp vk).trans (h.zf.unique lu (N+I).step)

theorem hasDepth (h : d.Inputs K) (sj : d.shift J) (N I : NatI h.zf) :
    lengthAt J N.val I.val (N+I).next.val := by
  obtain ⟨u,_,_,_,read⟩ := sj N.val N.nat I.val I.nat
  obtain ⟨p,op⟩ := h.zf.pairSet N.val I.val
  have len : lengthAt J N.val I.val u := ⟨p,op,(read _ op u).mpr rfl⟩
  exact depth h sj N I len ▸ len

theorem stoppedUnique (z : d.ZF) (ni : d.N i) (nj : d.N j)
    (p : stopped z J n t x i) (q : stopped z J n t x j) : i = j := by
  rcases (zf842 z).tri ni nj with a|a|a
  · exact (q.2 _ a p.1).elim
  · exact a
  · exact (p.2 _ a q.1).elim

theorem oneCylinder (h : d.Inputs K) (sj : d.shift J) (tc : E t d.C)
    (N I : NatI h.zf) (p : reached h.zf J N.val t x I.val) :
    ∃ s, fn (el (N+I).next.val) (el d.b) s ∧
      ∀ y, reached h.zf J N.val t y I.val → sub s y := by
  obtain ⟨k,u,l,fu,_,pu⟩ := p
  obtain rfl := depth h sj N I l
  refine ⟨u,fn842.mp fu,?_⟩
  rintro y ⟨k',v,l',fv,vy,pv⟩
  obtain rfl := depth h sj N I l'
  exact subTrans (paid.sub h tc pu pv (fn842.mp fu) (fn842.mp fv) (subRefl _)) vy

end IU846.Machine
