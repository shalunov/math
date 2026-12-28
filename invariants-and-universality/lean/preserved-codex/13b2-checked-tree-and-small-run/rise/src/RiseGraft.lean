import RiseCone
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

variable (M : Presentation O) 
theorem graft [Countable V.obj] (m : Universe V k χ H) (d : Describes Condition φ₀)
    (s : SyntaxAll.Single V φ₀ M.carrier M.edges V.omega V.empty y)
    (hy : V.mem y H) (hv : V.mem v H) (hK : V.mem K H) (c : Cone O p K)
    (hp : O.valid p)
    (good : ∀ {G : Set V.obj} (h : Generic O G), p ∈ G → h.mem (h.name v) (h.name y)) :
    ∃ w, V.mem w H ∧ SyntaxAll.Single V φ₀ M.carrier M.edges V.omega V.empty w ∧
      V.atPair w v p := by
  obtain ⟨T,t⟩ := V.cartesian (V.singleton v) K
  let w := V.sUnion (V.pair y T)
  have hT := small_product m (m.pair hv hv) hK t
  have hw := small_union m (m.pair hy hT)
  have row (u r) : V.atPair w u r ↔ V.atPair y u r ∨ u = v ∧ Refines O r p := by
    refine (union_iff V y T (V.ordered u r)).trans (or_congr Iff.rfl ?_)
    change V.atPair T u r ↔ _
    rw [product_entry t,c]
    exact and_congr ⟨fun a => ((V.laws.pair_spec _ _ _).mp a).elim id id,
      fun a => (V.laws.pair_spec _ _ _).mpr (.inl a)⟩ Iff.rfl
  have val {G : Set V.obj} (h : Generic O G) : h.name w = h.name y := by
    apply (extension M h).laws.ext
    intro z
    refine (h.members z w).trans ?_
    constructor
    · rintro ⟨u,r,b,l,rfl⟩
      rcases (row _ _).mp l with i|⟨rfl,i⟩
      · exact (h.members _ _).mpr ⟨_,_,b,i,rfl⟩
      exact good h (h.weaker _ b _ i)
    intro l
    obtain ⟨u,r,b,i,rfl⟩ := (h.members _ _).mp l
    exact ⟨_,_,b,(row _ _).mpr (.inl i),rfl⟩
  have sy := s
  obtain ⟨o,z,ho,hz,b⟩ := s
  have u (r) (hr : O.valid r) : Interpret V M.edges (Arg V w o z) φ₀ r :=
    true_single M d hr ho hz (fun g _ W B => (val g).trans (value_single M g d sy W B))
  have old := b
  obtain ⟨X,i,a,l⟩ := b
  refine ⟨w,hw,⟨o,z,ho,hz,V.adjoin X w,?_,?_,?_⟩,(row v p).mpr (.inr ⟨rfl,self hp⟩)⟩
  · intro r n e
    exact ⟨w,(V.adjoin_iff _ _ _).mpr (.inr rfl),u _ ((M.valid _).mp n)⟩
  · intro x r
    constructor
    · intro r₀
      have r₁ : O.valid r := by
        rcases (row _ _).mp r₀ with k|k
        · obtain ⟨_,_,_,_,e,_⟩ := (a _ _).mp k
          exact ((M.edge _ _).mp e).1
        exact k.2.1
      exact ⟨w,r,(V.adjoin_iff _ _ _).mpr (.inr rfl),r₀,(M.edge _ _).mpr (self r₁),u _ r₁⟩
    rintro ⟨w',t₁,r₁,r₂,r₃,r₄⟩
    rcases (V.adjoin_iff _ _ _).mp r₁ with k|rfl
    · exact (row _ _).mpr (.inl ((a _ _).mpr ⟨_,_,k,r₂,r₃,r₄⟩))
    have le := (M.edge _ _).mp r₃
    apply (row _ _).mpr
    rcases (row _ _).mp r₂ with e|⟨i₁,i₂⟩
    · exact .inl (saturation M old e le)
    exact .inr ⟨i₁,le.trans i₂⟩
  intro x i
  rcases (union_iff _ _ _ _).mp i with k|k
  · exact l x k
  obtain ⟨_,_,_,_,e⟩ := (t _).mp k
  exact ⟨_,_,e⟩

end IU13B2.Dyadic.InternalTree.Rise
