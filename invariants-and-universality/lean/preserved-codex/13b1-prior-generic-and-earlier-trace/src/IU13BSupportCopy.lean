import IU13BSupportFirm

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


/-- Recode the actual ω₁ name as a name on the smaller order using its
reader over the very same enumeration, with no choice of future filter. -/
theorem smaller (B : Presentation Ω') (m : V.Map b V.omega A) (π v : V.obj) :
    ∃ σ, ∀ {G}, ∀ g : Generic Ω' G,
      real (extension B g) (g.name σ) ∧ ∀ i, V.mem i V.omega →
        (g.mem (check B g i) (g.name σ) ↔ Scan V π v (Stream V b G) i) := by
  obtain ⟨R,r⟩ := V.relate A B.carrier (V.env b) (fun z => z 0 = z 1) (by int16410)
  change V.Rel A B.carrier R (fun x y => x = y) at r
  obtain ⟨Y,h⟩ := Hulls.table V B.carrier b π v R
  obtain ⟨σ,j⟩ := spells B Y
  refine ⟨σ,?_⟩
  intro G g
  have e : Stream V b (Pull V A R G) = Stream V b G := by
    ext n
    apply and_congr_right
    intro l
    have a := (m.2 _ l).1
    constructor
    · rintro ⟨_,p,k,w⟩
      exact ((r.2 _ _ a ((B.valid _).mpr (g.valid _ k))).mp w).symm ▸ k
    intro k
    exact ⟨a,_,k,(r.2 _ _ a ((B.valid _).mpr (g.valid _ k))).mpr rfl⟩
  refine ⟨(j g).1,fun i hi => ?_⟩
  rw [(j g).2 _ hi,table_read m h (to_meets B g).inside hi,e]

end IU13B1.Supports
