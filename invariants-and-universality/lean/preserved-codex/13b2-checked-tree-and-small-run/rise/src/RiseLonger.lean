import RiseSuccessorMatch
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

theorem long_stem (g : Generic (second A' f B') G) (m : V.mem i V.omega) :
    ∃ s H k, V.ordered s H ∈ G ∧ V.mem k V.omega ∧ Term V V.omega (C V) s i k := by
  obtain ⟨D,d⟩ := V.cut A'.Q (push V.omega (push (C V) (V.env i)))
    (fun z => ∃ s H k, z 0 = V.ordered s H ∧ V.mem k (z 1) ∧ Term V (z 1) (z 2) s (z 3) k)
    (by repeat first | apply dTerm | apply ZFCModel.D.some | apply ZFCModel.D.atom | apply ZFCModel.D.orderedEq | apply ZFCModel.D.both)
  obtain ⟨p,b,h|h⟩ := g.ground D
  · obtain ⟨_,s,H,k,rfl,t,u⟩ := (d _).mp h
    exact ⟨_,_,_,b,t,u⟩
  obtain ⟨s,H,a,rfl⟩ := split_stock A' (g.valid _ b)
  obtain ⟨u,v,l,_,_,z,o⟩ := grow A' B' a _ (V.laws.infinity.1.2 _ m)
  obtain ⟨k,k₀,t⟩ := z.1 _ (o _ (end_mem V i))
  have n := (stock_pair _ _ _).mpr v
  exact (h _ ⟨n,g.valid _ b,(edge_pair _ _ _ _ _ _ _ _).mpr l⟩
    ((d _).mpr ⟨n,_,_,_,rfl,k₀,t⟩)).elim

theorem in_hand (g : Generic (second A' f B') G) (m : V.mem x (C V)) :
    ∃ s H, V.ordered s H ∈ G ∧ V.mem x H := by
  obtain ⟨D,d⟩ := V.cut A'.Q (V.env x)
    (fun z => ∃ s H, z 0 = V.ordered s H ∧ V.mem (z 1) H) (by int16410)
  obtain ⟨p,b,h|h⟩ := g.ground D
  · obtain ⟨_,s,H,rfl,t⟩ := (d _).mp h
    exact ⟨_,_,b,t⟩
  obtain ⟨s,H,a,rfl⟩ := split_stock A' (g.valid _ b)
  obtain ⟨r,c⟩ := (A'.handsets _).mp a.2.1
  have z : V.mem (V.adjoin H x) A'.hands := (A'.handsets _).mpr
    ⟨fun _ q => ((V.adjoin_iff _ _ _).mp q).elim (r _) (fun y => y.symm ▸ m),finite_add c⟩
  have u := (stock_pair A' s _).mpr ⟨a.1,z,a.2.2⟩
  have t : Compare V V.omega (C V) f s (V.adjoin H x) s H :=
    ⟨refl _,fun _ i => (V.adjoin_iff _ _ _).mpr (.inl i),(refl_compare A' B' a).2.2⟩
  exact (h _ ⟨u,g.valid _ b,(edge_pair _ _ _ _ _ _ _ _).mpr t⟩
    ((d _).mpr ⟨u,_,_,rfl,(V.adjoin_iff _ _ _).mpr (.inr rfl)⟩)).elim

end IU13B2.Dyadic.InternalTree.Rise
