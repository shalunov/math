import IU13BPairOriginal

namespace IU13B1.HullDecisions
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


def SplitBy (V : ZFCModel.{0}) (P L A i x y : V.obj) :=
  ∃ u, V.mem u P ∧ V.mem u A ∧ early V u i ∧ V.atPair L x u ∧ ¬Bank13B2.common V P L y u

def Distinguishes (V : ZFCModel.{0}) (P L A i F : V.obj) :=
  ∀ x d y r, V.atPair F x d → V.atPair F y r → d ≠ r →
    SplitBy V P L A i x y ∨ SplitBy V P L A i y x

def FirstAt (V : ZFCModel.{0}) (R L j w d D x r : V.obj) :=
  ∃ n, V.mem n V.omega ∧ V.atPair w n r ∧ BelowOffer V L j d D x r ∧
    ∀ m, V.mem m n → ∀ s, V.atPair w m s →
      ∀ y, V.mem y R → V.atPair L y x → ¬BelowOffer V L j d D y s

def Selects (V : ZFCModel.{0}) (R L j w F D x r : V.obj) :=
  ∃ t d, V.atPair F t d ∧ V.atPair L x t ∧ FirstAt V R L j w d D x r

theorem dDistinguishes (V : ZFCModel.{0}) (P L A i F : Nat) :
    V.D (fun s => Distinguishes V (s P) (s L) (s A) (s i) (s F)) := by
  unfold Distinguishes SplitBy early support Bank13B2.common
  int16410

variable (it : Iteration V P L T D₀) (cj : Cut V P j R)
    (hi : V.mem i V.omegaTwo) (hj : V.mem j V.omegaTwo)
    (sub : V.sub i j) (ci : Cut V P i Q)
    (cl : Reading.ClosedPrefixes V A)
    (nw : V.Map w V.omega A) (ont : V.Onto w V.omega A)
    (ja : V.mem j A) (de : DenseOn V P L D)

include it cj in
theorem split_below (s : V.sub i j) (k : SplitBy V P L A i x y)
    (m : V.mem x R) (n : V.mem y R) (r : V.mem p R) (t : V.mem q R)
    (a : V.atPair L p x) (b : V.atPair L q y) :
    SplitBy V P L A j p q := by
  obtain ⟨u,up,ua,e,l,v⟩ := k
  have mp := ((cj _).mp m).1
  have np := ((cj _).mp n).1
  have pp := ((cj _).mp r).1
  have qp := ((cj _).mp t).1
  refine ⟨_,up,ua,early_mono s e,it.transitive _ _ _ pp mp up a l,?_⟩
  rintro ⟨z,hz,w₀,w₁⟩
  exact v ⟨_,hz,it.transitive _ _ _ hz qp np w₀ b,w₁⟩

end IU13B1.HullDecisions
