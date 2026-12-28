import RiseCylinderEvent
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


def BorelMap (V : ZFCModel.{0}) (f : V.obj) :=
  V.Map f (C V) (C V) ∧ ∀ A, COpen V A → Event V (fun x => V.mem (V.app f x) A)

def BasicHit (V : ZFCModel.{0}) (C₀ A f H k i x : V.obj) :=
  ∃ u, V.atPair H i u ∧ CylinderHit V C₀ A f k u x

theorem borel_map (h : BorelDigits V f) : BorelMap V f := by
  obtain ⟨W,b,c⟩ := words V
  obtain ⟨H,j,t⟩ := onto_of_small c ⟨_,(b _).mpr ⟨_,V.laws.infinity.1.1,refl _⟩⟩
  refine ⟨h.1,?_⟩
  intro A a
  obtain ⟨_,z⟩ := V.relate V.omega (C V)
    (push V.omega (push (C V) (push A (push f (V.env H)))))
    (fun s => ∃ i, V.mem i (s 2) ∧ BasicHit V (s 3) (s 4) (s 5) (s 6) (s 0) i (s 1))
    (by unfold BasicHit CylinderHit Inside MatchesWord; int16410)
  change V.Rel V.omega (C V) _ (fun k x =>
    ∃ i, V.mem i V.omega ∧ BasicHit V (C V) A f H k i x) at z
  refine (event_some z ?_).agree ?_
  · intro k m
    obtain ⟨_,v⟩ := V.relate V.omega (C V) (push (C V) (push A (push f (push H (V.env k)))))
      (fun s => BasicHit V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1))
      (by unfold BasicHit CylinderHit Inside MatchesWord; int16410)
    change V.Rel V.omega (C V) _ (BasicHit V (C V) A f H k) at v
    refine event_some v fun i n => (cylinder_hit h m A (V.app H i)).agree ?_
    exact fun _ _ => ⟨fun y => ⟨_,(j.2 _ n).2,y⟩,fun ⟨_,w,y⟩ => (map_at j w).symm ▸ y⟩
  intro x p
  constructor
  · rintro ⟨_,_,_,_,_,_,d,_,q,o⟩
    obtain rfl := map_at h.1 q
    exact d _ (h.1.2 _ p).1 o
  intro w
  obtain ⟨k,m,v⟩ := a.2 _ w
  obtain ⟨u,d⟩ := V.cut k (V.env (V.app f x)) (fun s => V.mem (s 0) (s 1)) (by int16410)
  change ∀ i, V.mem i u ↔ V.mem i k ∧ V.mem i (V.app f x) at d
  obtain ⟨i,n,rfl⟩ := t _ ((b _).mpr ⟨k,m,fun _ e => ((d _).mp e).1⟩)
  have l : MatchesWord V (V.app f x) (V.app H i) k := fun _ t =>
    ((d _).trans (and_iff_right t)).symm
  exact ⟨k,m,i,n,_,(j.2 _ n).2,fun _ q e => v _ q (fun _ s => (l _ s).trans (e _ s).symm),
    _,(h.1.2 _ p).2,l⟩

end IU13B2.Dyadic.InternalTree.Rise
