import RiseSwitchboard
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

def Signal (V : ZFCModel.{0}) (φ : Formula) (Q E U F p x i : V.obj) :=
  ∃ t f v, V.mem t U ∧ V.atPair F t f ∧ V.atPair E p t ∧ Checked V Q i v ∧
    Interpret V E (Arg V f x v) φ p

theorem signalF (φ : Formula) (Q E U F p x i : Nat) :
    Uniform (fun M s => Signal M φ (s Q) (s E) (s U) (s F) (s p) (s x) (s i)) := by
  unfold Signal
  repeat first | apply argF | apply checkedF | apply SyntaxAll.entryF | apply memF | apply con | apply exF

theorem signal_down (M : Presentation O) (l : V.atPair M.edges q p)
    (n : Signal V φ₀ M.carrier M.edges U F p x i) :
    Signal V φ₀ M.carrier M.edges U F q x i := by
  obtain ⟨t,f,w,u,v,z,r,g⟩ := n
  have k := (M.edge _ _).mp l
  exact ⟨_,_,_,u,v,(M.edge _ _).mpr (k.trans ((M.edge _ _).mp z)),r,
    (interpret_iff M _ _ k.1).mpr (IU11121.Forcing.monotone _ _ _
      ((interpret_iff M _ _ k.2.1).mp g) k)⟩

theorem signal_iff (M : Presentation O) (e : Encodes φ₀ Light)
    (m : V.Map F U B) (c : Screen V M.carrier M.edges b U)
    (g : Generic O G) (a : t ∈ G) (u : V.mem t U) :
    Light (extension M g) (g.name (V.app F t)) (g.name x) ((checkInclusion M g).j i) ↔
      ∃ p ∈ G, Signal V φ₀ M.carrier M.edges U F p x i := by
  constructor
  · intro l
    obtain ⟨v,h⟩ := labels_total V M.carrier i
    have w : φ₀.holds g.mem (g.name ∘ Arg V (V.app F t) x v) := by
      apply (e (extension M g) _).mpr
      change Light (extension M g) (g.name (V.app F t)) (g.name x) (g.name v)
      rw [←check_eq M g h]
      exact l
    obtain ⟨p,r,y⟩ := (g.truth _ _).mp w
    obtain ⟨q,j,k,z⟩ := g.directed _ a _ r
    exact ⟨_,j,t,_,v,u,(m.2 _ u).2,(M.edge _ _).mpr k,h,
      (interpret_iff M _ _ k.1).mpr (IU11121.Forcing.monotone _ _ _ y z)⟩
  rintro ⟨p,y,t',f,v,u',w,z,h,d⟩
  obtain rfl := single_choice M g c a (g.weaker _ y _ ((M.edge _ _).mp z)) u u'
  rw [map_at m w]
  have k := (e (extension M g) (g.name ∘ Arg V f x v)).mp ((satisfaction M g _ _).mpr ⟨_,y,d⟩)
  change Light (extension M g) (g.name f) (g.name x) (IU11121.Extension.check M g i)
  rw [check_eq M g h]
  exact k

end IU13B2.Dyadic.InternalTree.Rise
