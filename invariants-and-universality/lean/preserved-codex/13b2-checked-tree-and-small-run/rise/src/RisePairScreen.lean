import RiseProjected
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


theorem dBoth (V : ZFCModel.{0}) (T J a p q t v : Nat) :
    V.D (fun s => Both V (s T) (s J) (s a) (s p) (s q) (s t) (s v)) := by
  have l (i j k b : Nat) : V.D (fun s => V.atPair (s i) (s j) (V.ordered (s k) (s b))) := by
    obtain ⟨_,m⟩ := lineF i j k b
    exact ⟨_,m V⟩
  have w (i j k b c : Nat) : V.D (fun s => V.atPair (s i) (s j)
      (V.ordered (s k) (V.ordered (s b) (s c)))) := by
    obtain ⟨_,m⟩ := linkF i j k b c
    exact ⟨_,m V⟩
  unfold Both BelowSlot Construction.Row
  apply D.both
  · apply l
  int16410
  · apply w
  int16410
  apply w

theorem pair_screen (it : Iteration V P L T D₀)
    (p₀ : V.mem p P) (q₀ : V.mem q P) (u : CompatibleCuts V P L p q)
    (i : V.mem a V.omegaTwo) (m : support V p a ∨ support V q a)
    (k : Cut V P a Q) (e : Restricted V L Q E) (pr : Bank13B2.Prefix V q a b)
    (b₀ : V.mem b Q) :
    ∃ U F, Screen V Q E b U ∧ V.Map F U (Choices V T) ∧
      ∀ t, V.mem t U → Both V T D₀ a p q t (V.app F t) := by
  obtain ⟨_,r⟩ := V.relate Q (Choices V T) (push T (push D₀ (push a (push p (V.env q)))))
    (fun s => Both V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1)) (by apply dBoth)
  change V.Rel Q (Choices V T) _ (Both V T D₀ a p q) at r
  let M : Presentation (internalOrder (cut_order it.orderOn k)) := ⟨Q,E,fun _ => Iff.rfl,e⟩
  apply select_screen (graph_order M) (fun _ v => ((e _ _).mp v).1) b₀ r
  intro y h l
  obtain ⟨z,z₀,zq,zy⟩ := past it q₀ i k pr h ((e _ _).mp l).2.2
  obtain ⟨r',v,r₀,rz,_,x⟩ := projected it p₀ q₀ u i m z₀ zq
  obtain ⟨t,t₀⟩ := prefix_exists V r' a
  have j := x t t₀
  have g := (k _).mpr ⟨prefix_condition it r₀ (ord_mem V.laws.omegaTwo_spec.1.1 i) t₀,
    prefix_early t₀⟩
  obtain ⟨y₀,s⟩ := (k _).mp h
  exact ⟨_,_,g,(e _ _).mpr ⟨g,h,compress it i r₀ t₀ y₀ s
    (it.transitive _ _ _ r₀ z₀ y₀ rz zy)⟩,choice_bound j.1,j⟩

end IU13B2.Dyadic.InternalTree.Rise
