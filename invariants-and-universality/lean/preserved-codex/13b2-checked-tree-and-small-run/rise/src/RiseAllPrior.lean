import RiseCutTest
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


theorem prior_test (sys : System V P L T D₀ φ₀ ψ₀)
    (g : Generic (internalOrder sys.iter.orderOn) G) (k : Cut V P a Q)
    (sub : V.sub a V.omegaTwo) (lim : ∀ i, V.mem i a → V.mem (V.succ i) a) :
    segment V G Q = allShorter V G a Q := by
  ext p
  constructor
  · rintro ⟨h,m⟩
    refine ⟨m,?_⟩
    intro i n d pr
    obtain ⟨d₀,v,_⟩ := sys.iter.projections.restrict _ (sub _ n) _ _ (g.valid _ h) pr
    exact g.weaker _ h _ ⟨g.valid _ h,d₀,v⟩
  rintro ⟨m,h⟩
  obtain ⟨p₀,e⟩ := (k _).mp m
  exact ⟨(support_test sys g p₀).mpr (fun i w => h _ (lim _ (e i w))),m⟩

theorem full_prior (sys : System V P L T D₀ φ₀ ψ₀)
    (g : Generic (internalOrder sys.iter.orderOn) G) : G = allShorter V G V.omegaTwo P := by
  rw [←prior_test sys g (whole sys.iter) (refl _) (fun _ i => next_coord i)]
  ext p
  exact ⟨fun h => ⟨h,g.valid _ h⟩,And.left⟩

theorem genuine_limit (sys : System V P L T D₀ φ₀ ψ₀) (ha : V.mem a V.omegaTwo)
    (k : Cut V P a Q) (lim : ∀ i, V.mem i a → V.mem (V.succ i) a)
    (g : Generic (internalOrder sys.iter.orderOn) G) :
    Meets V Q L (allShorter V G a Q) :=
  (limit_test sys.iter ha k g).mpr
    (prior_test sys g k (V.laws.omegaTwo_spec.1.1.1 _ ha) lim)

theorem fused_test (sys : System V P L T D₀ φ₀ ψ₀) (ha : V.mem a V.omegaTwo)
    (k : Cut V P a Q) (lim : ∀ i, V.mem i a → V.mem (V.succ i) a)
    (c : Chain V Q L f g) (h : Threaded V f g q) (cf : Cofinal V a f)
    (gen : Generic (internalOrder sys.iter.orderOn) G) :
    q ∈ G ↔ ∀ i, V.mem i V.omega → V.app g i ∈ G :=
  exact_test sys.iter ha k c h cf gen (genuine_limit sys ha k lim gen)

end IU13B2.Dyadic.InternalTree.Rise
