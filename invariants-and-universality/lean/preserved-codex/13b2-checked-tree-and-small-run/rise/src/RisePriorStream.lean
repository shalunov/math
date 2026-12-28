import RiseAllPrior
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

variable {A' : Stock V} {B' : V.Map f (C V) (C V)}


theorem prior_stream (sys : System V P L T D₀ φ₀ ψ₀) (ha : V.mem a V.omegaTwo)
    (k : Cut V P a Q) (lim : ∀ i, V.mem i a → V.mem (V.succ i) a)
    {M : Presentation (internalOrder (cut_order sys.iter.orderOn k))}
    (w : Setup M H A U f a b π τ d r v X Y Z forms)
    (g : Generic (internalOrder sys.iter.orderOn) G) :
    Stream V b (segment V G Q) = Shorter V π X Z (Stream V b (segment V G Q)) := by
  rw [shorter w.read.domain w.read.full w.masks w.closed w.coords]
  ext i
  constructor
  · rintro ⟨n,y⟩
    exact ⟨n,(w.read.domain.2 _ n).1,(M.valid _).mpr y.2,
      closed_cut sys.iter ha k g _ y⟩
  rintro ⟨n,_,p,t⟩
  refine ⟨n,?_⟩
  rw [prior_test sys g k (V.laws.omegaTwo_spec.1.1.1 _ ha) lim]
  exact ⟨(M.valid _).mp p,fun _ m _ pr => (t _ ⟨_,m,pr⟩).1⟩

theorem checked_limit (sys : System V P L T D₀ φ₀ ψ₀) (ha : V.mem a V.omegaTwo)
    (k : Cut V P a Q) (lim : ∀ i, V.mem i a → V.mem (V.succ i) a)
    {M : Presentation (internalOrder (cut_order sys.iter.orderOn k))}
    (w : Setup M H A U f a b π τ d r v X Y Z forms)
    (g : Generic (internalOrder sys.iter.orderOn) G) :
    let g' := segment_generic sys.iter ha k g
    let J := Shorter V π X Z (Stream V b (segment V G Q))
    (Pass V π d r X Y J ↔ Hits V M.carrier M.edges A (segment V G Q)) ∧
    (Pass V π d r X Y J → ∀ i, V.mem i V.omega →
      ((extension M g').mem (IU11121.Extension.check M g' i) (g'.name τ) ↔ Scan V π v J i)) := by
  intro g' J
  obtain ⟨c,_,_⟩ := w.check g' (closed_cut sys.iter ha k g)
  have e := prior_stream sys ha k lim w g
  unfold J
  rw [←e]
  exact ⟨c,fun h => w.read.digit g' h.2.2.2.2⟩

end IU13B2.Dyadic.InternalTree.Rise
