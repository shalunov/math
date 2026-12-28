import RiseChosenTerm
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

def Series (V : ZFCModel.{0}) (r : V.obj) :=
  ∀ i, V.mem i V.omega → ∃ k, V.mem k V.omega ∧ Term V V.omega (C V) r i k

def FromStems (e : Inclusion V W') (G : Set V.obj) (r : W'.obj) :=
  ∀ z, W'.mem z r ↔ ∃ s H, V.ordered s H ∈ G ∧ W'.mem z (e.j s)

theorem from_stems (g : Generic (second A' f B') G) (w : Visible e F' G) :
    ∃ r, FromStems e G r := by
  obtain ⟨r,c⟩ := W'.cut (e.j A'.tags) (push (e.j A'.stems) (push (e.j A'.hands) (W'.env F')))
    (fun z => ∃ s H, W'.mem s (z 1) ∧ W'.mem H (z 2) ∧ W'.atPair (z 3) s H ∧ W'.mem (z 0) s)
    (by int16410)
  refine ⟨r,?_⟩
  intro z
  apply (c _).trans
  constructor
  · rintro ⟨_,_,_,m,h,t,k⟩
    obtain ⟨s,_,rfl⟩ := (e.members _ _).mp m
    obtain ⟨H,_,rfl⟩ := (e.members _ _).mp h
    change W'.mem (W'.ordered (e.j s) (e.j H)) F' at t
    rw [←e.ordered,w] at t
    obtain ⟨p,u,b⟩ := t
    exact ⟨_,_,e.inj _ _ b ▸ u,k⟩
  rintro ⟨s,H,u,v⟩
  have a := (stock_pair A' s H).mp (g.valid _ u)
  have t := (transferSub e _ _).mpr ((A'.stemsets _).mp a.1).1
  exact ⟨t _ v,_,_,(e.mem _ _).mpr a.1,(e.mem _ _).mpr a.2.1,(w _).mpr ⟨_,u,e.ordered _ _⟩,v⟩

theorem series (g : Generic (second A' f B') G) {r : W'.obj} (w : FromStems e G r) :
    Series W' r := by
  intro i n
  obtain ⟨i,h,rfl⟩ := (digit e _).mp n
  obtain ⟨s,H,k,b,q,u⟩ := long_stem g h
  have a := (stock_pair A' _ _).mp (g.valid _ b)
  have l := (digit e _).mpr ⟨_,q,rfl⟩
  have v := (transferTerm e _ _ _ _ _).mpr u
  rw [e.natural] at v
  refine ⟨_,l,copy_term (widen_term e (scope e a) l v) ?_ l⟩
  intro m m₀ x x₀ y y₀
  refine ⟨fun z => (w _).mpr ⟨s,H,b,z⟩,?_⟩
  intro z
  obtain ⟨t,K,j,p⟩ := (w _).mp z
  obtain ⟨_,d,ds,dt⟩ := g.directed _ b _ j
  obtain ⟨v,F,v₀,rfl⟩ := split_stock A' (g.valid _ d)
  have s' := (edge_pair _ _ _ _ _ _ _ _).mp ds.2.2
  have t' := (edge_pair _ _ _ _ _ _ _ _).mp dt.2.2
  obtain ⟨B⟩ := stock_exists W'
  exact fixed_layer (pair_up e B v₀).2.2 ((transferSub e _ _).mpr s'.1) n l
    (widen_term e (scope e a) l (by rw [←e.natural]; exact (transferTerm e _ _ _ _ _).mpr u))
    m₀ x₀ y₀ (((transferSub e _ _).mpr t'.1) _ p)

end IU13B2.Dyadic.InternalTree.Rise
