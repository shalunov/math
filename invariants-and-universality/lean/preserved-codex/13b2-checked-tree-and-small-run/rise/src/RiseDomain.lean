import RiseInjection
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

variable (M : Presentation O)

theorem name_domain [Countable V.obj] (s : SyntaxAll.Single V φ₀ M.carrier M.edges V.omega V.empty y)
    (d : Describes Condition φ₀) (u : Universe V k χ H) (m : V.mem y H) :
    ∃ J, V.mem J H ∧ DenseOn V M.carrier M.edges J ∧
      (∀ x z, V.mem x J → V.atPair M.edges z x → V.mem z J) ∧
      ∀ x, V.mem x J ↔ ∃ v, V.atPair y v x := by
  obtain ⟨J,b⟩ := V.cut (children V y) (V.env y) (fun s => ∃ v, V.atPair (s 1) v (s 0)) (by int16410)
  have e (x) : V.mem x J ↔ ∃ v, V.atPair y v x := by
    refine (b _).trans ⟨fun g => g.2,?_⟩
    rintro ⟨v,r⟩
    exact ⟨(V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr ⟨_,r,
      (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,_,r⟩
  have hs := s
  obtain ⟨_,_,_,_,n⟩ := hs
  have open₀ (x z) (h : V.mem x J) (l : V.atPair M.edges z x) : V.mem z J := by
    obtain ⟨v,r⟩ := (e _).mp h
    exact (e _).mpr ⟨v,saturation M n r ((M.edge _ _).mp l)⟩
  refine ⟨J,u.subset (small_union u (small_union u m)) (fun _ j => ((b _).mp j).1),
    ⟨?_,?_⟩,open₀,e⟩
  · intro x i
    obtain ⟨_,r⟩ := (e _).mp i
    obtain ⟨_,_,w,_⟩ := n
    obtain ⟨_,_,_,_,l,_⟩ := (w _ _).mp r
    exact (M.valid _).mpr ((M.edge _ _).mp l).1
  intro x i
  obtain ⟨G,g,x₀⟩ := generate O ((M.valid _).mp i)
  let B := extension M g
  obtain ⟨W⟩ := stock_exists B
  obtain ⟨Z⟩ := triple_presentation W
  obtain ⟨p,hp,_⟩ := weakest B
  have a := (triple_iff W p B.empty B.empty).mpr ⟨hp,empty_stock W,
    fun _ j => (B.laws.empty_spec _ j).elim⟩
  have l := (Z.valid _).mpr a
  rw [←value_single M g d s W Z] at l
  obtain ⟨v,t,r,f,_⟩ := (g.members _ _).mp l
  obtain ⟨q,_,q₀,q₁⟩ := g.directed _ r _ x₀
  exact ⟨q,(e _).mpr ⟨_,saturation M n f q₀⟩,(M.edge _ _).mpr q₁⟩

theorem refine_screen (h : DenseOn V M.carrier M.edges J)
    (k₀ : ∀ x y, V.mem x J → V.atPair M.edges y x → V.mem y J)
    (_b₀ : O.valid b) : ∃ U, V.sub U J ∧ Screen V M.carrier M.edges b U := by
  obtain ⟨X,x⟩ := V.cut J (push M.edges (V.env b))
    (fun s => V.atPair (s 1) (s 0) (s 2)) (by int16410)
  change ∀ s, V.mem s X ↔ V.mem s J ∧ V.atPair M.edges s b at x
  obtain ⟨T,t⟩ := V.cartesian (V.singleton b) X
  obtain ⟨U,_,i⟩ := thin_exists (graph_order M) T b
  have l : V.sub U X := by
    intro u w
    obtain ⟨_,v,_,f,a⟩ := i.1 _ w
    obtain ⟨m,n⟩ := (x _).mp ((product_entry t _ _).mp f).2
    exact (x _).mpr ⟨k₀ _ _ m a,(M.edge _ _).mpr (((M.edge _ _).mp a).trans ((M.edge _ _).mp n))⟩
  refine ⟨U,fun _ u => ((x _).mp (l _ u)).1,fun _ u => ((x _).mp (l _ u)).2,i.2.1,?_⟩
  intro s sb
  have z := (M.edge _ _).mp sb
  obtain ⟨p,j,e⟩ := h.2 _ ((M.valid _).mpr z.1)
  have q := (x _).mpr ⟨j,(M.edge _ _).mpr (((M.edge _ _).mp e).trans z)⟩
  have sp := h.1 _ j
  obtain ⟨u,m,r,g,a,c⟩ := i.2.2 _ ⟨sp,p,sp,(product_entry t _ _).mpr
    ⟨(V.laws.pair_spec _ _ _).mpr (.inl rfl),q⟩,(graph_order M).refl _ sp⟩
  exact ⟨u,m,r,g,(M.edge _ _).mpr (((M.edge _ _).mp c).trans ((M.edge _ _).mp e)),a⟩

end IU13B2.Dyadic.InternalTree.Rise
