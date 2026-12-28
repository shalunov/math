import RiseSeries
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

def Rate (V : ZFCModel.{0}) (r x y j : V.obj) :=
  ∀ i, V.mem i V.omega → ¬V.mem i j →
    ∀ v, Out V V.omega (C V) r i x v → MatchesWord V y v i

theorem committed (g : Generic (second A' f B') G) (x₀ : V.mem x (C V)) :
    ∃ j, V.mem j V.omega ∧ ∀ i, V.mem i V.omega → ¬ V.mem i j →
      ∃ s H v, V.ordered s H ∈ G ∧ Out V V.omega (C V) s i x v ∧ MatchesWord V (V.app f x) v i := by
  obtain ⟨s,H,a,y⟩ := in_hand g x₀
  obtain ⟨j,j₀,_,z⟩ := ((stock_pair A' _ _).mp (g.valid _ a)).2.2
  refine ⟨_,j₀,?_⟩
  intro i m b
  obtain ⟨t,K,k,d,k₀,u⟩ := long_stem g m
  obtain ⟨_,q,l,h⟩ := g.directed _ a _ d
  obtain ⟨w,F,_,rfl⟩ := split_stock A' (g.valid _ q)
  obtain ⟨v,e,_,_⟩ := term_total u k₀ x
  have o := Out.mono ((edge_pair _ _ _ _ _ _ _ _).mp h.2.2).1 e
  obtain ⟨_,_,p,r⟩ := ((edge_pair _ _ _ _ _ _ _ _).mp l.2.2).2.2 _ y
  refine ⟨_,_,_,q,o,?_⟩
  rw [map_at B' p]
  apply r _ m _ _ o.1 o
  rintro ⟨_,_,⟨n,_,p,_,l,t,_⟩⟩
  exact b (z _ m _ p _ l _ n t)

theorem old_rate (g : Generic (second A' f B') G) {r : W'.obj} (w : FromStems e G r)
    (x₀ : V.mem x (C V)) :
    ∃ j, W'.mem j W'.omega ∧ Rate W' r (e.j x) (e.j (V.app f x)) j := by
  obtain ⟨j,j₀,u⟩ := committed g x₀
  refine ⟨_,(digit e _).mpr ⟨_,j₀,rfl⟩,?_⟩
  intro i m d y h
  obtain ⟨i,i₀,rfl⟩ := (digit e _).mp m
  obtain ⟨s,H,v,k,z,p⟩ := u _ i₀ (fun b => d ((e.mem _ _).mpr b))
  have o := (transferOut e _ _ _ _ _ _).mpr z
  rw [e.natural] at o
  have t := (widen_out (scope e ((stock_pair A' _ _).mp (g.valid _ k))) (old_space e)).mpr o
  obtain ⟨_,l,b⟩ := series g w _ m
  obtain ⟨_,_,_,q⟩ := term_total b l (e.j x)
  have a := Out.mono (show W'.sub (e.j s) r from fun _ h' => (w _).mpr ⟨s,H,k,h'⟩) t
  rw [(q _ h).trans (q _ a).symm]
  exact (transferWord e _ _ _).mpr p

end IU13B2.Dyadic.InternalTree.Rise
