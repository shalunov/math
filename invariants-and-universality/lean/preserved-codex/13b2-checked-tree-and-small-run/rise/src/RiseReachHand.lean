import RiseZeroFibres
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

theorem wide_stem (g : Generic (second A' f B') G)
    (v : V.mem H A'.hands) (n : V.mem l V.omega) :
    ∃ t K, V.ordered t K ∈ G ∧ V.sub H K ∧
      ∀ i, V.mem i l → ∃ k, V.mem k V.omega ∧ Term V V.omega (C V) t i k := by
  obtain ⟨D,d⟩ := V.cut A'.Q (push H (push l (push V.omega (V.env (C V)))))
    (fun u => ∃ t K, u 0 = V.ordered t K ∧ V.sub (u 1) K ∧
      ∀ i, V.mem i (u 2) → ∃ k, V.mem k (u 3) ∧ Term V (u 3) (u 4) t i k)
    (by repeat first | apply dTerm | apply ZFCModel.D.some | apply ZFCModel.D.every | apply ZFCModel.D.atom | apply ZFCModel.D.orderedEq | apply ZFCModel.D.imp | apply ZFCModel.D.both)
  obtain ⟨p,b,h|h⟩ := g.ground D
  · obtain ⟨_,t,K,rfl,m,u⟩ := (d _).mp h
    exact ⟨t,K,b,m,u⟩
  obtain ⟨s,K,a,rfl⟩ := split_stock A' (g.valid _ b)
  obtain ⟨t,u,q,_,_,w,z⟩ := grow A' B' a l n
  let U := V.sUnion (V.pair H K)
  have y : V.mem (V.ordered t U) A'.Q :=
    (stock_pair _ _ _).mpr ⟨u.1,merge_family A'.handsets v a.2.1,u.2.2⟩
  have k : Compare V V.omega (C V) f t U s K :=
    ⟨q.1,fun _ j => (union_iff _ _ _ _).mpr (.inr j),q.2.2⟩
  exact (h _ ⟨y,g.valid _ b,(edge_pair _ _ _ _ _ _ _ _).mpr k⟩ ((d _).mpr
    ⟨y,t,U,rfl,fun _ j => (union_iff _ _ _ _).mpr (.inl j),fun _ i => w.1 _ (z _ i)⟩)).elim

theorem inside_stem (g : Generic (second A' f B') G)
    {r : W'.obj} (w : FromStems e G r) (a : PairOK A' s H) (b : W'.sub (e.j s) r)
    (n : V.mem l V.omega) (v : Dyadic.Span V V.omega (C V) s l)
    (u : V.ordered t K ∈ G)
    (d : ∀ i, V.mem i l → ∃ k, V.mem k V.omega ∧ Term V V.omega (C V) t i k) :
    V.sub s t := by
  intro p h
  obtain ⟨i,m,x,y,i₀,m₀,x₀,y₀,rfl⟩ := (A'.table _).mp (((A'.stemsets _).mp a.1).1 _ h)
  have i' := v.2 _ i₀ _ m₀ _ x₀ _ y₀ h
  obtain ⟨_,k,z⟩ := d _ i'
  obtain ⟨a',b',j,q⟩ := (w _).mp (b _ ((e.mem _ _).mpr h))
  obtain ⟨_,y',x',m'⟩ := g.directed _ u _ j
  obtain ⟨_,_,l',rfl⟩ := split_stock A' (g.valid _ y')
  exact fixed_layer l'.2.2 ((edge_pair _ _ _ _ _ _ _ _).mp x'.2.2).1 (small n _ i') k z m₀ x₀ y₀
    (((edge_pair _ _ _ _ _ _ _ _).mp m'.2.2).1 _ ((e.mem _ _).mp q))

end IU13B2.Dyadic.InternalTree.Rise
