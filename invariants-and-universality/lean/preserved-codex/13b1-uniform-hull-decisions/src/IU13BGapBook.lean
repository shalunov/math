import IU13BGapAlong

namespace IU13B1.Gap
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


theorem tests_exist (V : ZFCModel.{0}) (P L t p q : V.obj) :
    ∃ D, V.mem D (V.power P) ∧ Distinguishes V P L t p q D := by
  obtain ⟨D,l⟩ := V.cut P (push P (push L (push t (push p (V.env q)))))
    (fun s => (V.atPair (s 2) (s 0) (s 4) ∧ V.atPair (s 2) (s 0) (s 5)) ∨
      ApartEarlier V (s 1) (s 2) (s 3) (s 0) (s 4) ∨
      ApartEarlier V (s 1) (s 2) (s 3) (s 0) (s 5))
    (by unfold ApartEarlier Bank13B2.Prefix Bank13B2.common; int16410)
  exact ⟨_,(V.laws.power_spec _ _).mpr (fun _ m => ((l _).mp m).1),l⟩

def TestBook (V : ZFCModel.{0}) (P L t T b : V.obj) :=
  V.Product P P T ∧ V.Map b T (V.power P) ∧
    ∀ p q, V.mem p P → V.mem q P → Distinguishes V P L t p q (V.app b (V.ordered p q))

theorem book (V : ZFCModel.{0}) (P L t : V.obj) : ∃ T b, TestBook V P L t T b := by
  obtain ⟨T,e⟩ := V.cartesian P P
  obtain ⟨R,y⟩ := V.relate T (V.power P) (push P (push L (V.env t)))
    (fun s => ∃ p q, s 0 = V.ordered p q ∧ Distinguishes V (s 2) (s 3) (s 4) p q (s 1))
    (by unfold Distinguishes ApartEarlier Bank13B2.Prefix Bank13B2.common; int16410)
  change V.Rel T (V.power P) R (fun x D => ∃ p q, x = V.ordered p q ∧ Distinguishes V P L t p q D) at y
  obtain ⟨b,m,r⟩ := select y (by
    intro x h
    obtain ⟨p,q,_,_,rfl⟩ := (e _).mp h
    obtain ⟨D,k,l⟩ := tests_exist V P L t p q
    exact ⟨D,k,p,q,rfl,l⟩)
  refine ⟨T,b,e,m,?_⟩
  intro p q hp hq
  obtain ⟨x,z,w,l⟩ := r _ ((product_entry e p q).mpr ⟨hp,hq⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj w
  exact l

end IU13B1.Gap
