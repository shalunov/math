import RiseExact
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

def Fits (V : ZFCModel.{0}) (L i t d : V.obj) :=
  ∃ x, Bank13B2.Prefix V d i x ∧ V.atPair L t x

def Front (V : ZFCModel.{0}) (P Q L A i b F : V.obj) :=
  (∀ t d, V.atPair F t d → V.mem t Q ∧ V.atPair L t b ∧ V.mem d P ∧ V.mem d A ∧ Fits V L i t d) ∧
  (∀ t d u e, V.atPair F t d → V.atPair F u e → Bank13B2.common V Q L t u → d = e) ∧
  ∀ x, V.mem x Q → V.atPair L x b → ∃ t d, V.atPair F t d ∧ Bank13B2.common V Q L x t

def Tracks (V : ZFCModel.{0}) (R L j q F : V.obj) :=
  ∀ t d, V.atPair F t d → ∀ y, V.mem y R → V.atPair L y q → V.atPair L y t → Fits V L j y d

def Reaches (V : ZFCModel.{0}) (P L A i j : V.obj) :=
  ∀ Q R, Cut V P i Q → Cut V P j R →
    ∀ b F, Reading.Master V Q L A b → Front V P Q L A i b F →
      ∃ q, Reading.Master V R L A q ∧ Bank13B2.Prefix V q i b ∧ Tracks V R L j q F

theorem frontF (P Q L A i b F : Nat) :
    Uniform (fun M s => Front M (s P) (s Q) (s L) (s A) (s i) (s b) (s F)) := by
  unfold Front Fits Bank13B2.Prefix Bank13B2.common
  packetFO

theorem reachesF (P L A i j : Nat) :
    Uniform (fun M s => Reaches M (s P) (s L) (s A) (s i) (s j)) := by
  unfold Reaches Tracks Fits
  repeat first | apply frontF | apply masterF | apply cutF | apply preF | apply SyntaxAll.entryF
               | apply memF | apply con | apply toF | apply allF | apply exF

theorem earlier_prefix (it : Iteration V P L T D₀) (d : V.mem p P) (e : early V p i) :
    Bank13B2.Prefix V p i p := by
  intro x
  refine ⟨fun l => ⟨l,?_⟩,fun g => g.1⟩
  obtain ⟨a,v,rfl⟩ := ((it.conditions _).mp d).1.1 x l
  exact ⟨_,_,rfl,e _ ⟨_,l⟩⟩

theorem fits_down (it : Iteration V P L T D₀) (o : V.Ordinal i) (d₀ : V.mem d P)
    (m : V.mem x P) (l : V.mem y P) (r : V.atPair L y x) (h : Fits V L i x d) :
    Fits V L i y d := by
  obtain ⟨z,t,g⟩ := h
  exact ⟨_,t,it.transitive _ _ _ l m (prefix_condition it d₀ o t) r g⟩

theorem same_level (it : Iteration V P L T D₀) (o : V.Ordinal i) : Reaches V P L A i i := by
  intro Q R c r b F m j
  obtain rfl := cut_unique c r
  obtain ⟨x,y⟩ := (c _).mp m.1
  refine ⟨b,m,earlier_prefix it x y,?_⟩
  intro t d k p p₀ _ l
  obtain ⟨a,_,u,_,s⟩ := j.1 t d k
  exact fits_down it o u ((c _).mp a).1 ((c _).mp p₀).1 l s

theorem restrict_edge (it : Iteration V P L T D₀) (o : V.Ordinal i)
    (d₀ : V.mem d P) (e₀ : V.mem x P) (l : V.atPair L x d)
    (a₀ : Bank13B2.Prefix V x i p) (b₀ : Bank13B2.Prefix V d i q) : V.atPair L p q :=
  (it.order _ _ (prefix_condition it e₀ o a₀) (prefix_condition it d₀ o b₀)).mpr
    (both_prefixes o a₀ b₀ ((it.order _ _ e₀ d₀).mp l))

theorem fits_weaken (it : Iteration V P L T D₀) (o : V.Ordinal i)
    (d₀ : V.mem d P) (e₀ : V.mem p P) (l : V.atPair L d p)
    (m : V.mem x P) (h : Fits V L i x d) : Fits V L i x p := by
  obtain ⟨r,t⟩ := prefix_exists V p i
  obtain ⟨y,w,u⟩ := h
  exact ⟨_,t,it.transitive _ _ _ m (prefix_condition it d₀ o w) (prefix_condition it e₀ o t)
    u (restrict_edge it o e₀ d₀ l w t)⟩

end IU13B2.Dyadic.InternalTree.Rise
