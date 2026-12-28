import RiseRecoverRow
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

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

variable {K' E' : ZFCModel.{0}} {ι' : Inclusion V K'} {ν' : Inclusion V E'} {j' : Inclusion K' E'}

def JointRows {V K E : ZFCModel.{0}} (v : Inclusion V E) (j : Inclusion K E)
    (a : V.obj) (D : E.obj) :=
  ∀ x y, K.mem x (C K) → K.mem y (C K) → ∃ b i n, V.mem b a ∧ V.mem i V.omegaOne ∧ V.mem n V.omegaOne ∧
    E.app (E.app D (v.j b)) (v.j i) = j.j x ∧ E.app (E.app D (v.j b)) (v.j n) = j.j y

theorem packing {X Y Z : K'.obj} {U S H D A F X' Y' Z' : E'.obj}
    (k : ∀ z, j'.j (ι'.j z) = ν'.j z) (s : CellsAgree ι' ν' a V.omega X X')
    (s' : CellsAgree ι' ν' a V.omega Y Y') (s'' : CellsAgree ι' ν' a V.omegaOne Z Z')
    (v : ν'.j V.omegaOne = E'.omegaOne) (v' : ν'.j V.omegaTwo = E'.omegaTwo)
    (i : V.mem a V.omegaTwo) (l : Listed ν' j' a D) (d : StageList E' U S H D)
    (q : ThreeTables E' D A F X' Y' Z') (m : E'.Map F (C E') (C E')) :
    JointRows ν' j' a D ∧ Packed ι' ν' j' a X Y Z D A F := by
  have b' (b) (p : V.mem b a) : E'.mem (ν'.j b) E'.omegaTwo :=
    v' ▸ (ν'.mem _ _).mpr (V.laws.omegaTwo_spec.1.1.1 _ i _ p)
  constructor
  · intro x y t w
    obtain ⟨b,i,n,j,k,r,h,u⟩ := l _ _ t w
    have e := (d _ (b' b j)).1
    exact ⟨_,_,_,j,k,r,map_at e h,map_at e u⟩
  intro b i j h
  have y : E'.mem (ν'.j i) E'.omegaOne := v ▸ (ν'.mem _ _).mpr h
  have e := ((d _ (b' b j)).1.2 _ y).1
  obtain ⟨r,t,w⟩ := q _ _ (b' _ j) y
  exact ⟨fun _ a => recover_row k s j h r a e,fun _ a => recover_row k s' j h t a (m.2 _ e).1,
    fun _ n => (s'' _ _ _ j h n).trans (w _ (v ▸ (ν'.mem _ _).mpr n))⟩

end IU13B2.Dyadic.InternalTree.Rise
