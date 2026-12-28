import RiseFactorTower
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

theorem repeat_array (V : ZFCModel.{0}) {f : V.obj} (h : V.Map f V.omegaOne (C V)) :
    ∃ X, ∀ b i, V.mem b V.omegaTwo → V.mem i V.omegaOne → RowReal V V.omega X b i (V.app f i) := by
  obtain ⟨I,u⟩ := V.cartesian V.omegaOne V.omega
  obtain ⟨X,d⟩ := V.relate V.omegaTwo I (V.env f)
    (fun s => ∃ i n y, s 1 = V.ordered i n ∧ V.atPair (s 2) i y ∧ V.mem n y) (by int16410)
  refine ⟨X,?_⟩
  intro b i p q n r
  apply Iff.trans _ (d.2 _ _ p ((product_entry u _ _).mpr ⟨q,r⟩)).symm
  refine ⟨fun z => ⟨_,_,_,rfl,(h.2 _ q).2,z⟩,?_⟩
  rintro ⟨_,_,_,t,w,m⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) t
  rw [map_at h w]
  exact m

theorem assemble_rows (V : ZFCModel.{0}) (X a : V.obj) :
    ∃ f, V.Map f V.omegaOne (C V) ∧ ∀ i, V.mem i V.omegaOne →
      RowReal V V.omega X a i (V.app f i) := by
  obtain ⟨_,d⟩ := V.relate V.omegaOne (C V) (push V.omega (push X (V.env a)))
    (fun s => RowReal V (s 2) (s 3) (s 4) (s 0) (s 1))
    (by unfold RowReal
        repeat first | apply dCell3 | apply ZFCModel.D.every | apply ZFCModel.D.atom | apply ZFCModel.D.iff | apply ZFCModel.D.imp)
  exact select d (fun i _ => read_row V X a i)

theorem recover_array {X : K'.obj} {Y f : E'.obj}
    (k : ∀ z, j'.j (ι'.j z) = ν'.j z) (s : CellsAgree ι' ν' a V.omega X Y)
    (b₀ : V.mem b a) (a₀ : V.mem a V.omegaTwo)
    (h : ∀ b i, E'.mem b E'.omegaTwo → E'.mem i E'.omegaOne → RowReal E' E'.omega Y b i (E'.app f i))
    (l : E'.Map f E'.omegaOne (C E'))
    (u : ι'.j V.omegaOne = K'.omegaOne) (v : ν'.j V.omegaOne = E'.omegaOne)
    (v' : ν'.j V.omegaTwo = E'.omegaTwo) :
    ∃ y, K'.Map y K'.omegaOne (C K') ∧ j'.j y = f := by
  obtain ⟨y,m,w⟩ := assemble_rows K' X (ι'.j b)
  refine ⟨_,m,arrays_equal ι' ν' j' k u v m l ?_⟩
  intro i p n q
  have r := w _ (u ▸ (ι'.mem _ _).mpr p)
  have t := h _ _ (v' ▸ (ν'.mem _ _).mpr (V.laws.omegaTwo_spec.1.1.1 _ a₀ _ b₀)) (v ▸ (ν'.mem _ _).mpr p)
  exact (r _ ((digit ι' _).mpr ⟨_,q,rfl⟩)).trans
    ((s _ _ _ b₀ p q).trans (t _ ((digit ν' _).mpr ⟨_,q,rfl⟩)).symm)

end IU13B2.Dyadic.InternalTree.Rise
