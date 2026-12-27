import GeneratedPool1645
import NamedTensor1645
import BridgeFit1645
import TensorAmbient1645

/-! Closing a specified family of diagrams. No exponent restriction
or bound on the cardinality of the Boolean algebra enters this step.
The larger all-diagrams hypothesis of IU1645.Rich is not used. -/
noncomputable section
namespace IU.Model1636.Mixed
open Cardinal IU1631 IU1632 IU1645
open scoped Classical
variable {B X I J : Type} [CompleteBooleanAlgebra B] {κ : Cardinal.{0}}

/-- A section presentation that includes the requested generators. -/
structure Presentation [Group X] (F : (I → X) → X)
    (c : Palette B (Ultra B) X κ) : Prop where
  closed : c.Closed
  operation : ∀ u : I → Color κ, ∃ j, (fun d => F fun i => c.rep (u i) d) = c.rep j
  point : c.pt = id

section
variable [Group X] [Finite I] {F : (I → X) → X} {c : Palette B (Ultra B) X κ}

theorem close (hk : ℵ₀ ≤ κ) (hj : #J ≤ κ) (F : (I → X) → X)
    (g : J → Ultra B → X) :
    ∃ c : Palette B (Ultra B) X κ, Presentation F c ∧ ∀ j, c.covered (g j) := by
  obtain ⟨v,hv⟩ := Eval.stone B
  obtain ⟨rep,hg,h1,hi,hm,ho⟩ := generatedPool hk hj g F
  let c : Palette B (Ultra B) X κ := ⟨v,id,hv,rep,zeroColor hk⟩
  refine ⟨c,⟨c.closedOf h1 hi hm,ho,rfl⟩,fun j => ?_⟩
  obtain ⟨i,h⟩ := hg j
  rw [h]
  exact c.hasRep i

namespace Presentation
variable (h : Presentation F c)
include h

omit [Finite I] in
theorem stone (p : B) : c.v.run {U | U.holds p} = p := by
  simpa only [h.point,id_eq] using c.read p

/- The bridge uses the original sections on every ultrafilter. -/
omit [Finite I] in
def bridge (x : Src B κ X) (hx : ∀ i, c.covered (fun U => x U i)) : Bridge c x F where
  y i U := x U i
  mem := hx
  eq p _ _ he := (congrArg c.v.run (Set.ext fun U => (he U).symm)).trans (h.stone p)
  one p _ he := (h.stone p).ge.trans (c.v.mono he)
  mul p _ _ _ he := (h.stone p).ge.trans (c.v.mono he)
  op p _ _ he := (h.stone p).ge.trans (c.v.mono he)

end Presentation
end

section
variable [CommGroup X] [Finite I] {F : (I → X) → X} {c : Palette B (Ultra B) X κ}
namespace Presentation
variable (h : Presentation F c)
include h

/-- The operation uses this closed set of representatives on every piece. -/
theorem operate {p : B} {x : I → Val B κ} {s : I → Ultra B → X}
    (ht : ∀ i, c.Track p (x i) (s i)) :
    c.Track p ((c.tensor F).op x) (fun U => F fun i => s i U) := by
  have hu := c.encoded (q := p) (c.closure F h.operation (x := fun i => c.decode (x i))
    (fun i => c.hasDecode _))
  exact ⟨hu.mem,c.v.trans hu.eq (c.v.cong F (fun i => (ht i).eq))⟩

theorem laws (add : ∀ x i y, F (Function.update x i (x i * y)) =
    F x * F (Function.update x i y)) : (c.tensor F).Laws ⊤ := by
  have ab : c.group.abelian ⊤ := by
    refine ⟨h.closed.laws,fun _ _ _ _ hx hy => ?_⟩
    exact ((c.track hx).mul (c.track hy) h.closed).same
      ((c.track hy).mul (c.track hx) h.closed) (fun _ => mul_comm _ _)
  refine ⟨fun _ => ab,ab,?_,?_,?_⟩
  · intro p _ x hx
    exact (h.operate (fun i => c.track (hx i))).mem
  · intro p _ x y hx hy he
    exact (h.operate (fun i => c.track (hx i))).le (h.operate (fun i => c.track (hy i)))
      (c.v.cong F (fun i => (he i).trans (c.decode_congr _ _)))
  · intro p _ x hx i y hy
    have tx := fun j => c.track (hx j)
    have ty := c.track hy
    exact (h.operate (Palette.tracksUpdate i tx ((tx i).mul ty h.closed))).same
      ((h.operate tx).mul (h.operate (Palette.tracksUpdate i tx ty)) h.closed)
        (fun U => add _ i (c.decode y U))

end Presentation
end
end IU.Model1636.Mixed
