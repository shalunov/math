import RisePieceAgreement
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

def ZeroRule (V : ZFCModel.{0}) (g : V.obj) :=
  ∀ x, V.mem x (C V) → Eventual V V.omega x → V.app g x = V.empty

theorem zero_rule (b : Generic (first V) G) (j : Inclusion (Ext b) W')
    (l : ∀ x, j.j (ck b x) = e.j x)
    {r g H : W'.obj} (z : RealizedSeries W' (j.j (Dyadic.F b)) r g H) :
    ZeroRule W' g := by
  intro x h v
  obtain ⟨y,w,t,rfl⟩ := descend_dyadic e h v
  have u := ((f_total b).2 _ (((emb b).mem _ _).mpr w)).2
  change (Ext b).atPair (Dyadic.F b) (ck b y) ((Ext b).app (Dyadic.F b) (ck b y)) at u
  rw [dyadic_zero b w t] at u
  have s := (j.graph _ _ _).mpr u
  rw [l,j.zero] at s
  exact map_at z.2.1.1 (z.2.2.2 _ _ s).1

def DyadicAgreement (V : ZFCModel.{0}) :=
  ∀ x y, V.Map x V.omegaOne (C V) → V.InjOn x V.omegaOne → V.Map y V.omegaOne (C V) →
    ∃ r g H f j, RealizedSeries V f r g H ∧ ZeroRule V g ∧ V.mem j V.omega ∧
      PieceMatch V r x y (V.app H j) j

theorem dyadic_agreement (sys : System V P L T D₀ φ₀ ψ₀) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G) :
    DyadicAgreement (extension M g) := by
  intro x y m h n
  have c : Bank13B2.Club V V.omegaTwo :=
    ⟨refl _,fun _ u => ⟨_,next_coord u,end_mem _ _⟩,fun _ i _ => i⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,z,t,o⟩ := successor_match sys hc M g m h n c
  obtain ⟨i,k,r,v,H,_,d⟩ := realize_factor z t
  obtain ⟨j,j₀,p⟩ := cover_match d.1 d.2.1 d.2.2.1 m n (o i k).2 (fun _ _ u => (d.2.2.2 _ _ u).2)
  exact ⟨r,v,H,_,j,d,zero_rule (factor_first z) i k d,j₀,p⟩

end IU13B2.Dyadic.InternalTree.Rise
