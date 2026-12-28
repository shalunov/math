import RiseSignal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

def TestsLike (V : ZFCModel.{0}) (φ : Formula) (Q E U F o p x y : V.obj) :=
  ∀ i q, V.mem i o → V.atPair E q p → Signal V φ Q E U F q x i →
    ∃ r, V.atPair E r q ∧ Signal V φ Q E U F r y i

theorem imply_light (M : Presentation O) (e : Encodes φ₀ Light)
    (m : V.Map F U B) (c : Screen V M.carrier M.edges b U)
    (g : Generic O G) (a : t ∈ G) (u : V.mem t U) (p₀ : p ∈ G)
    (h : TestsLike V φ₀ M.carrier M.edges U F V.omega p x y)
    (i₀ : V.mem i V.omega) :
    Light (extension M g) (g.name (V.app F t)) (g.name x) ((checkInclusion M g).j i) →
    Light (extension M g) (g.name (V.app F t)) (g.name y) ((checkInclusion M g).j i) := by
  rw [signal_iff M e m c g a u, signal_iff M e m c g a u]
  rintro ⟨q,j,k⟩
  obtain ⟨v,w,f,l⟩ := g.directed p p₀ q j
  obtain ⟨D,d⟩ := V.cut M.carrier
    (push M.carrier (push M.edges (push U (push F (push y (V.env i))))))
    (fun s => Signal V φ₀ (s 1) (s 2) (s 3) (s 4) (s 0) (s 5) (s 6))
    (by obtain ⟨_,z⟩ := signalF φ₀ 1 2 3 4 0 5 6; exact ⟨_,z V⟩)
  obtain ⟨z,r,s|s⟩ := g.ground D
  · exact ⟨_,r,((d _).mp s).2⟩
  obtain ⟨b',_,n,r'⟩ := g.directed v w z r
  obtain ⟨y',eq,k'⟩ := h i b' i₀ ((M.edge _ _).mpr (n.trans f))
    (signal_down M ((M.edge _ _).mpr (n.trans l)) k)
  have a' := (M.edge _ _).mp eq
  exact (s y' (a'.trans r') ((d _).mpr ⟨(M.valid _).mpr a'.1,k'⟩)).elim

def Separates (V : ZFCModel.{0}) (φ : Formula) (Q E U F o a T D : V.obj) :=
  ∀ p x y, Construction.Row V T a p x → Construction.Row V T a p y →
    TestsLike V φ Q E U F o p x y → TestsLike V φ Q E U F o p y x →
      ∀ z, z = V.ordered x y → Construction.Row V D a p z

theorem separatesF (φ : Formula) (Q E U F o a T D : Nat) :
    Uniform (fun M s => Separates M φ (s Q) (s E) (s U) (s F) (s o) (s a) (s T) (s D)) := by
  unfold Separates TestsLike Construction.Row
  repeat first | apply signalF | apply lineF | apply pairF | apply SyntaxAll.entryF | apply memF
               | apply toF | apply con | apply allF | apply exF

end IU13B2.Dyadic.InternalTree.Rise
