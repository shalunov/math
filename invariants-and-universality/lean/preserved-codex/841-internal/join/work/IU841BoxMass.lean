import IU841Box
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}


open IU842 (mass cyl)
variable {P p t A B D U H J : M}
variable {h : d.Inputs K}

theorem boxMass (c : Paired h.zf P p t) (lm : IU842.law d.z d.w (allY P) m)
    (fair : FairMass h P m) (ap' : sub A P) (n : NatI h.zf)
    (x B : M) (b : Box p t A n.val x B) :
    mass (zf842 h.zf) m B = (mass (zf842 h.zf) m A).divN (denomPos h n) := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  let a := mass z m A
  let R (i : M) := ∀ x B j y, Box p t A i x B → IU842.G d.I i j → IU842.G m B y →
    IU842.portion d.z d.w j a.val y
  let S (i : NatI h.zf) := ∀ x B, Box p t A i.val x B → mass z m B = a.divN (denomPos h i)
  have eq (i : NatI h.zf) : S i ↔ R i.val := by
    constructor
    · intro s x B j y b ij by'
      rw [apUnique h.unitCode.1.1 ij (digitAt h.zf _ i),← z.valMass lm by',s x B b]
      exact (Mass.portionIff a (denomPos h i)).mpr rfl
    · intro r x B b
      exact Mass.ext ((Mass.portionIff a (denomPos h i)).mp
        (r _ _ _ _ b (digitAt h.zf _ i) (z.atMass lm (boxInside c b))))
  refine internalInd h.zf S R (by fm) eq ?_ ?_ n x B b
  · intro w U b
    have inv : IU842.inverseImage p A U := by
      intro u
      constructor
      · intro q
        obtain ⟨s,_,us,_,sa,_⟩ := (b u).mp q
        exact ⟨s,us,sa⟩
      · rintro ⟨s,us,sa⟩
        obtain ⟨r,⟨_,ur⟩,_⟩ := c.right.2 u (apTyped c.left.1 us).1
        exact (b u).mpr ⟨s,r,us,ur,sa,fun i iz => (z.empty i iz).elim⟩
    have inj : Function.Injective (fun i : NatI h.zf => i+i) := by
      intro i j e
      exact oddInjective (congrArg NN.next e)
    have tr := subInvariant h c.space lm fair c.left _ inj c.evenBit
    rw [pushMass h.zf lm lm tr ap' inv]
    apply Mass.ext
    apply z.cutExt a.ok (a.divN (denomPos h 0)).ok
    intro v w vw
    let q := Q.ofRat z vw
    have e : q.timesN (Dn h 0) = q := by unfold Q.timesN; rw [denomZero,one_mul]
    change q.below a.val ↔ q.below (a.divN (denomPos h 0)).val
    rw [Mass.readDiv,e]
  · intro i ih w D b
    obtain ⟨U,bu⟩ := boxExists h.zf c A i.val w
    have sum := boxHalf c lm fair i bu b
    rw [ih w U bu,← twiceDiv h a i,Mass.divAdd] at sum
    exact le_antisymm (le_of_not_gt fun lt => (add_lt_add lt lt).ne sum.symm)
      (le_of_not_gt fun lt => (add_lt_add lt lt).ne sum)

end
end IU841.Link
