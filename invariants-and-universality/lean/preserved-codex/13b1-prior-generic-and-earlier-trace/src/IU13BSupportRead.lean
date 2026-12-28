import IU13BSupportDescent

namespace IU13B1.Supports
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}


variable {h : V.obj}

/-- A single lower name and its signed evaluations agree with *every*
completion of the same filter segment on the larger order. -/
def Accurate (M : Presentation Ω) (N : Presentation Ω') (J h q σ ν : V.obj) :=
  Reliable M h q σ ∧ ∀ {G F}, ∀ (g : Generic Ω G) (z : Generic Ω' F),
    q ∈ G → segment V F J = G →
    ∃ e : Inclusion (extension M g) (extension N z),
      (∀ x, e.j ((checkInclusion M g).j x) = (checkInclusion N z).j x) ∧
      e.j (g.name σ) = z.name ν ∧
      ∀ U W, Evaluator M h V.empty (V.succ V.one) V.empty U →
        Evaluator N h V.empty (V.succ V.one) V.empty W → ∀ x, real V x →
        ((extension M g).atPair (g.name U) (g.name σ) (check M g x) ↔
          (extension N z).atPair (z.name W) (z.name ν) (check N z x))

theorem read_cut (M : Presentation Ω) (N : Presentation Ω')
    (m : V.Map b V.omega A) (pair : Pairing V h) (rel : Reliable N h q ν)
    (valid : Ω.valid q)
    (st : ∀ {G}, Generic Ω G → q ∈ G → Stable N A b π ν s r v G J) :
    ∃ σ, Accurate M N J h q σ ν := by
  obtain ⟨σ,sm⟩ := smaller M m π v
  have lift {G F} (g : Generic Ω G) (z : Generic Ω' F) (x : q ∈ G)
      (e : segment V F J = G) :
      ∃ j : Inclusion (extension M g) (extension N z),
        (∀ y, j.j ((checkInclusion M g).j y) = (checkInclusion N z).j y) ∧
        j.j (g.name σ) = z.name ν ∧ Admits M g h σ := by
    subst G
    obtain ⟨j,k,_,_⟩ := segment_inclusion N z M g
    have rd := ((st g x).every z rfl).2.2
    have a := rel.2 z x.1
    have w := same_word M N g z j k (sm g).1 a.1
      (fun i hi => ((sm g).2 i hi).trans (rd i hi).symm)
    exact ⟨j,k,w,admissible M N g z j k (sm g).1 pair a w⟩
  refine ⟨σ,⟨valid,?_⟩,?_⟩
  · intro G g x
    obtain ⟨F,z,e⟩ := (st g x).full
    obtain ⟨_,_,_,a⟩ := lift g z x e
    exact a
  intro G F g z x e
  obtain ⟨j,k,w,a⟩ := lift g z x e
  refine ⟨j,k,w,?_⟩
  intro U W l t y hy
  have b := Sparse.value_in M g pair l a hy (checkInclusion N z) j k
  rw [w] at b
  subst G
  exact b.trans (t z _ _ (rel.2 z x.1).1 (real_image (checkInclusion N z) hy)).symm

end IU13B1.Supports
