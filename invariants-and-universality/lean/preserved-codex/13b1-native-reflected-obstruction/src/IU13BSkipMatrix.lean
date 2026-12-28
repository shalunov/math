import IU13BSkipTruth

namespace IU13B1.Skipped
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

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}

open IU13B1.Prior

open IU13B1.Gap

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}

open IU13B1.HullDecisions IU13B1.Motion
variable {A₀ : Stock V} {C' a' p' q' : V.obj}

open IU13B.ModelBT.Wadge.Rank
variable {A₂ B₂ C₂ D₂ X₂ Y₂ t₂ U₂ P₂ L₂ T₂ : W'.obj} {e : Inclusion V W'}

variable {g : V.obj}


theorem refute_matrix (V : ZFCModel.{0}) (π A c f : V.obj) :
    ∃ S, ∀ x y a b, real V x → real V y → V.Map a V.omega V.omega → V.Map b V.omega V.omega →
      (Projective.matrix V S x y a b ↔ Refute V V.omega π V.empty V.one V.two A c f x y a b) := by
  obtain ⟨P,p⟩ := V.cartesian (V.power V.omega) (V.power V.omega)
  obtain ⟨Y,l⟩ := V.map_space V.omega V.omega
  obtain ⟨Q,w⟩ := V.cartesian Y Y
  obtain ⟨S,d⟩ := V.relate P Q
    (push V.omega (push π (push V.empty (push V.one (push V.two (push A (push c (V.env f))))))))
    (fun s => ∃ x y a b, s 0 = V.ordered x y ∧ s 1 = V.ordered a b ∧
      Refute V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) x y a b)
    (by repeat first | apply dRefute | apply ZFCModel.D.orderedEq |
      apply ZFCModel.D.both | apply ZFCModel.D.some)
  change V.Rel P Q S (fun i j => ∃ x y a b, i = V.ordered x y ∧ j = V.ordered a b ∧
      Refute V V.omega π V.empty V.one V.two A c f x y a b) at d
  refine ⟨S,fun x y a b hx hy ma mb => ?_⟩
  unfold Projective.matrix
  rw [d.2 _ _ ((p _).mpr ⟨x,y,hx,hy,rfl⟩) ((w _).mpr ⟨a,b,(l _).mpr ma,(l _).mpr mb,rfl⟩)]
  constructor
  · rintro ⟨_,_,_,_,s,k,e⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) s
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) k
    exact e
  exact fun e => ⟨_,_,_,_,rfl,rfl,e⟩

end IU13B1.Skipped
