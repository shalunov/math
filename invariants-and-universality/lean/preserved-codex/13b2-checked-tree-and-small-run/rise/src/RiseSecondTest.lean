import RiseReachHand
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

theorem stem_test (z : Generic (second A' f B') G)
    {r g H' : W'.obj} (w : FromStems e G r) (d : RealizedSeries W' (e.j f) r g H')
    (a : PairOK A' s H) :
    V.ordered s H ∈ G ↔ Compare W' W'.omega (C W') g r (e.j H) (e.j s) (e.j H) := by
  have forward (t K) (m : V.ordered t K ∈ G) : W'.sub (e.j t) r :=
    fun _ p => (w _).mpr ⟨t,K,m,p⟩
  constructor
  · intro b
    refine ⟨forward s H b,refl _,?_⟩
    intro x h
    obtain ⟨x,m,rfl⟩ := (e.members _ _).mp h
    have x₀ := ((A'.handsets _).mp a.2.1).1 _ m
    have p := (e.graph _ _ _).mpr (B'.2 _ x₀).2
    refine ⟨_,old_real e (B'.2 _ x₀).1,(d.2.2.2 _ _ p).1,?_⟩
    intro i n t v _ u
    obtain ⟨i,i₀,rfl⟩ := (digit e _).mp n
    obtain ⟨t',K,_,j,l,o⟩ := long_stem z i₀
    obtain ⟨_,k,ks,kt⟩ := z.directed _ b _ j
    obtain ⟨s',H₀,q,rfl⟩ := split_stock A' (z.valid _ k)
    have y := compare_up e q a ((edge_pair _ _ _ _ _ _ _ _).mp ks.2.2)
    obtain ⟨_,_,y₀,b₀⟩ := y.2.2 _ h
    obtain rfl := (map_at (lift_map e B') p).symm.trans (map_at (lift_map e B') y₀)
    obtain ⟨v',m',_⟩ := term_total o l x
    have o' := Out.mono ((edge_pair _ _ _ _ _ _ _ _).mp kt.2.2).1 m'
    have z' := (transferOut e _ _ _ _ _ _).mpr o'
    rw [e.natural] at z'
    have out := (widen_out (scope e q) (old_space e)).mpr z'
    rw [one_out d.1 n u (Out.mono (forward _ _ k) out)]
    exact b₀ _ n t _ out.1 out
  intro h
  obtain ⟨l,n,c⟩ := a.2.2
  obtain ⟨t,K,b,m,u⟩ := wide_stem z a.2.1 n
  have q := (stock_pair A' _ _).mp (z.valid _ b)
  apply z.weaker _ b
  refine ⟨z.valid _ b,(stock_pair _ _ _).mpr a,(edge_pair _ _ _ _ _ _ _ _).mpr
    ⟨inside_stem z w a h.1 n c b u,m,?_⟩⟩
  intro x x₀
  have p := B'.2 _ (((A'.handsets _).mp a.2.1).1 _ x₀)
  refine ⟨_,p.1,p.2,(tests_iff e q a).mp ?_⟩
  obtain ⟨_,_,k,y⟩ := h.2.2 _ ((e.mem _ _).mpr x₀)
  obtain rfl := (map_at d.2.1.1 (d.2.2.2 _ _ ((e.graph _ _ _).mpr p.2)).1).symm.trans (map_at d.2.1.1 k)
  exact fun _ m h _ j t' => y _ m h _ j (Out.mono (forward _ _ b) t')

end IU13B2.Dyadic.InternalTree.Rise
