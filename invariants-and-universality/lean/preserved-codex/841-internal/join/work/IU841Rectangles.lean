import IU841PulseValues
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


def Rectangle (p t U A B : M) := ∀ x y, across p t U x y ↔ E x A ∧ E y B

theorem Rectangle.transpose (r : Rectangle p t U A B) : Rectangle t p U B A := by
  intro x y
  rw [and_comm,← r]
  exact ⟨fun ⟨w,wu,wx,wy⟩ => ⟨w,wu,wy,wx⟩,fun ⟨w,wu,wy,wx⟩ => ⟨w,wu,wx,wy⟩⟩

theorem rectanglePulse (h : d.Inputs K) (lr : d.raw R) (ac : sub A d.C)
    (rect : Rectangle p t U A B) (ef : ReadsSections d p t R U f)
    (by' : ap R B y) : Pulse d f A y := by
  constructor
  · intro i ia
    apply (ef.2 _ _ (ac _ ia)).mpr
    exact ⟨B,fun j => ((rect _ _).trans (and_iff_right ia)).symm,by'⟩
  · intro i ic no
    apply (ef.2 _ _ ic).mpr
    exact ⟨d.z,fun j => ⟨fun z => ((zf842 h.zf).empty _ z).elim,fun e =>
      (no ((rect _ _).mp e).1).elim⟩,lr.2.1⟩

theorem rectangleMatch (h : d.Inputs K) (ll : d.raw L) (lr : d.raw R)
    (sl : Small d L) (sr : Small d R) (rect : Rectangle p t U A B)
    (ax : ap L A x) (by' : ap R B y) (i : NatI h.zf) (xi : matchCut d x (grid h i 1).val)
    (left : Joint d p t L R U a) (right : Joint d t p R L U r)
    {b e : Money h.zf} (ma : matchCut d a b.val) (mr : matchCut d r e.val) :
    b = e := by
  obtain ⟨f,ff,ef,va⟩ := left
  obtain ⟨g,fg,eg,vr⟩ := right
  obtain ⟨z,fz⟩ := realize h (apTyped lr.1.1 by').2
  have yz : matchCut d y z.val := (matchIff h).mpr ⟨(apTyped lr.1.1 by').2,z.ok,fz⟩
  have ps := rectanglePulse h lr (apTyped ll.1.1 ax).1 rect ⟨ff,ef⟩ by'
  have qs := rectanglePulse h ll (apTyped lr.1.1 by').1 rect.transpose ⟨fg,eg⟩ ax
  exact (pulseOuter h ll ff (apTyped lr.1.1 by').2 (smallBelow h lr sr by') ps ax i xi va yz ma).trans
    (pulseInner h lr fg (apTyped ll.1.1 ax).2 (smallBelow h ll sl ax) qs by' i xi vr yz mr).symm

theorem pairedIndices (z : d.ZF) (n : NatI z) :
    ∃ i j : NatI z, ∀ k : NatI z, (k+k < n ↔ k < i) ∧ ((k+k).next < n ↔ k < j) := by
  obtain ⟨a,b,sum,e⟩ := position z n.nat
  let j : NatI z := ⟨a,sum.1⟩
  rw [addUnique z sum (addVal z j j)] at e
  have odd (k : NatI z) : (k+k).next < n ↔ k < j :=
    oddLT z (addVal z k k) (addVal z j j) (k+k).step e
  rcases e with e|e
  · refine ⟨j,j,fun k => ⟨?_,odd k⟩⟩
    rw [← show j+j = n from NN.ext e]
    exact doubleLT z (addVal z k k) (addVal z j j)
  · refine ⟨j.next,j,fun k => ⟨?_,odd k⟩⟩
    rw [← show (j+j).next = n from nextEq z e]
    constructor
    · intro lt
      by_contra bad
      have jk := lt_of_lt_of_le (NN.nextGt j) (le_of_not_gt bad)
      exact (NN.nextLe (show j+j < k+k from add_lt_add jk jk)).not_gt lt
    · intro lt
      by_contra bad
      have jk := lt_of_lt_of_le (NN.nextGt _) (le_of_not_gt bad)
      exact (NN.nextLe (show j < k from
        (doubleLT z (addVal z j j) (addVal z k k)).mp jk)).not_gt lt
end
end IU841.Link
