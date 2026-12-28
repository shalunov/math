import IU13BSupportCopy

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


/-- Reflection of the single pointed code itself, with the same tags
and root, so the code can be submitted to the lower evaluator. -/
theorem code_down {E' : ZFCModel.{0}} (e : Inclusion V E') {W' : E'.obj}
    (pair : Pairing V b) (tn : V.mem t V.omega) (gn : V.mem s V.omega)
    (un : V.mem u V.omega)
    (pt : SyntaxTree.Point E' E'.omega (e.j b) (e.j s) (e.j u) (e.j r))
    (rep : SyntaxTree.Represents E' E'.omega (E'.power E'.omega)
      (e.j b) (e.j t) (e.j s) (e.j u) (e.j r) W') :
    SyntaxTree.Point V V.omega b s u r ∧
      ∃ W, SyntaxTree.Represents V V.omega (V.power V.omega) b t s u r W := by
  have nat (i) (m : V.mem i V.omega) : E'.mem (e.j i) E'.omega :=
    (Reading.digit e _).mpr ⟨i,m,rfl⟩
  refine ⟨fun i j hi hj a c => e.inj _ _ (pt _ _ (nat i hi) (nat j hj)
    ((SyntaxTree.bit_image e pair gn un hi).mpr a)
    ((SyntaxTree.bit_image e pair gn un hj).mpr c)),?_⟩
  obtain ⟨Q,i,_,⟨hi,bit,tbl,wf⟩,_,_⟩ := rep
  obtain ⟨j,m,rfl⟩ := (Reading.digit e _).mp hi
  obtain ⟨R,hR⟩ := Candidate.decode V b t r
  have law : SyntaxTree.Match e R Q := fun i k m n =>
    (tbl _ _ (nat _ m) (nat _ n)).trans
      ((SyntaxTree.bit_image e pair tn m n).trans (hR.2 _ _ m n).symm)
  have found := SyntaxTree.descend e wf law
  obtain ⟨x,vx⟩ := Candidate.total found m
  obtain ⟨W,c⟩ := SyntaxTree.total V.omega (V.power V.omega) x
  exact ⟨W,R,j,x,⟨m,(SyntaxTree.bit_image e pair gn un m).mp bit,hR.2,found⟩,vx,c⟩

end IU13B1.Supports
