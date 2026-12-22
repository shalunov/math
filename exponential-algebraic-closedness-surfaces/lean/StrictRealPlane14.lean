module
public import StrictFromFour14
@[expose] public section
noncomputable section
open Set Filter Topology Module
namespace EAC.ResultI.StrictCone
variable {n : ℕ}

def conjugate (x : Vec n) : Vec n := fun i => star (x i)

theorem addMap_conjugate {k : ℕ} (A : Rows k n) (x : Vec n) :
    addMap A (conjugate x) = conjugate (addMap A x) := by
  funext i
  simp [addMap,lin,conjugate,star_sum,star_mul',map_intCast]

theorem conjugate_imaginary (v : Fin 2 → ℝ) :
    conjugate (imaginaryBase v) = -imaginaryBase v := by
  ext j; simp [conjugate,imaginaryBase]

/-- A conjugation-stable additive plane gives exact ordinary contact in
every ambient dimension and for arbitrary toric fibre dimension. Its
entire imaginary base has real trace zero in the actual regular-flat
closure, even if zero itself is not regular. -/
theorem ordinary_real_plane {W : Set (Point n)} {X : Set (Vec n)}
    (hx : ClosedPrime X) (plane : finrank ℂ (Submodule.span ℂ X) = 2)
    (stable : ∀ x ∈ X, conjugate x ∈ X) (gd : GoodDirection W X) : OrdinarySheet W X := by
  obtain ⟨A,hi,dom,w,reg⟩ := gd
  obtain ⟨s,hs,hl⟩ := linear_sheet hx plane dom
  refine ⟨A,hi,dom,univ,isOpen_univ,s,?_,univ,univ_nonempty,isOpen_univ,?_⟩
  · intro u _
    exact ⟨s.toContinuousLinearMap.analyticAt u,(hs u).1,(hs u).2,
      mem_of_superset self_mem_nhdsWithin (fun x hX => hl x hX)⟩
  intro v _
  refine ⟨mem_univ _,?_⟩
  change realTrace s v ∈ _
  let y := imaginaryBase v
  have cy : addMap A (conjugate (s y)) = -y := by
    rw [addMap_conjugate,(hs y).2,conjugate_imaginary]
  have E : conjugate (s y) = -s y := calc
    _ = s (addMap A (conjugate (s y))) := (hl _ (stable _ (hs y).1)).symm
    _ = -s y := by rw [cy,map_neg]
  have z : realTrace s v = 0 := by
    funext j
    have h := congrArg Complex.re (congrFun E j)
    change (s y j).re = 0
    have h' : (s y j).re = -(s y j).re := by simpa [conjugate] using h
    linarith
  rw [z]
  exact regular_zero_closure reg

end EAC.ResultI.StrictCone
end
