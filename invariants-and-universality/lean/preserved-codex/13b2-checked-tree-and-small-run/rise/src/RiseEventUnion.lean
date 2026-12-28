import RiseEvent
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


variable {predicate : V.obj → V.obj → Prop}

theorem event_some (h : V.Rel V.omega (C V) R predicate)
    (d : ∀ n, V.mem n V.omega → Event V (predicate n)) :
    Event V (fun x => ∃ n, V.mem n V.omega ∧ predicate n x) := by
  obtain ⟨_,k⟩ := V.relate V.omega (V.power (C V)) (push R (V.env (C V)))
    (fun s => ∀ x, V.mem x (s 1) ↔ V.mem x (s 3) ∧ V.atPair (s 2) (s 0) x) (by int16410)
  change V.Rel V.omega (V.power (C V)) _ (fun n B =>
    ∀ x, V.mem x B ↔ V.mem x (C V) ∧ V.atPair R n x) at k
  obtain ⟨F,m,t⟩ := select k (by
    intro n _
    obtain ⟨B,b⟩ := V.cut (C V) (push R (V.env n))
      (fun s => V.atPair (s 1) (s 2) (s 0)) (by int16410)
    exact ⟨B,(V.laws.power_spec _ _).mpr (fun _ i => ((b _).mp i).1),b⟩)
  have eq (n) (i : V.mem n V.omega) (x) (p : V.mem x (C V)) :
      V.mem x (V.app F n) ↔ predicate n x :=
    (t _ i _).trans ((and_iff_right p).trans (h.2 _ _ i p))
  have b (n) (i : V.mem n V.omega) : BorelC V (V.app F n) := by
    obtain ⟨B,g,e⟩ := d _ i
    have u : V.app F n = B := by
      apply V.laws.ext
      intro x
      by_cases z : V.mem x (C V)
      · exact (eq _ i _ z).trans (e _ z).symm
      exact iff_of_false (fun j => z ((t _ i _).mp j).1) (fun j => z (g.1 _ j))
    exact u.symm ▸ g
  obtain ⟨U,u⟩ := union_of m
  refine ⟨U,borel_union m b u,?_⟩
  intro x i
  exact (u _).trans (exists_congr fun _ => and_congr_right fun t => eq _ t _ i)

theorem event_all (h : V.Rel V.omega (C V) R predicate)
    (d : ∀ n, V.mem n V.omega → Event V (predicate n)) :
    Event V (fun x => ∀ n, V.mem n V.omega → predicate n x) := by
  obtain ⟨_,k⟩ := V.relate V.omega (C V) (V.env R)
    (fun s => ¬ V.atPair (s 2) (s 0) (s 1)) (by int16410)
  have l : V.Rel V.omega (C V) _ (fun n x => ¬ predicate n x) :=
    ⟨k.1,fun _ _ i j => (k.2 _ _ i j).trans (not_congr (h.2 _ _ i j))⟩
  exact (event_some l fun n i => (d n i).neg).neg.agree fun _ _ =>
    ⟨fun w _ t => Classical.byContradiction fun j => w ⟨_,t,j⟩,
      fun f ⟨_,i,h⟩ => h (f _ i)⟩

end IU13B2.Dyadic.InternalTree.Rise
