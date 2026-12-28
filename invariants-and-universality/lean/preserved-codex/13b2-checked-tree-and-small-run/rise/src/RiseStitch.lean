import RisePatch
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

theorem patch_value (h : Generic O G) (j : Screen V M.carrier M.edges b U)
    (f₀ : V.Map F U B) (l : Cone O b K) (a₀ : Patch V M.edges U F K y w)
    (i : t ∈ G) (m : V.mem t U) (u : h.mem (h.name (V.app F t)) (h.name y)) :
    h.name w = h.name (V.app F t) := by
  apply (extension M h).laws.ext
  intro z
  refine (h.members z w).trans ?_
  constructor
  · rintro ⟨x,p,s,e,rfl⟩
    obtain ⟨_,_,r,v,b₀,k,c,d⟩ := (a₀ _ _).mp e
    obtain rfl := single_choice M h j i (h.weaker _ s _ ((M.edge _ _).mp c)) m b₀
    rw [map_at f₀ k]
    exact (satisfaction M h (.mem 0 1) (push x (V.env v))).mpr ⟨_,s,d⟩
  intro r
  obtain ⟨d,p,_,e,o⟩ := (h.members _ _).mp u
  rw [←o] at r
  obtain ⟨x,q,_,n,rfl⟩ := (h.members _ _).mp r
  have x₀ : V.mem x (children V (V.sUnion (children V y))) := by
    have dy := child_mem e
    exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr ⟨_,
      (V.laws.union_spec _ _).mpr ⟨_,dy,n⟩,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,
      (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
  obtain ⟨r,b₀,c⟩ := (h.truth (push x (V.env (V.app F t))) (.mem 0 1)).mp (show h.mem (h.name x) (h.name (V.app F t)) from o ▸ r)
  obtain ⟨s,g,s₀,s₁⟩ := h.directed _ b₀ _ i
  have g₀ := (l _).mpr (s₁.trans ((M.edge _ _).mp (j.1 _ m)))
  have g₁ := (interpret_iff M _ _ s₀.1).mpr (IU11121.Forcing.monotone _ _ _ c s₀)
  exact ⟨_,_,g,(a₀ _ _).mpr ⟨x₀,g₀,t,_,m,(f₀.2 _ m).2,(M.edge _ _).mpr s₁,g₁⟩,rfl⟩

theorem uniform_child [Countable V.obj] (d : Describes Condition φ₀)
    (ord : V.Ordinal a) (st : RankStage V a H)
    (pool : Pool V φ₀ M.carrier M.edges V.omega V.empty H N)
    (raw : Belongs V M.edges b n N) (hb : O.valid b)
    (j : Screen V M.carrier M.edges b U) (f₀ : V.Map F U B)
    (ok : ∀ t, V.mem t U → Belongs V M.edges t (V.app F t) N) :
    ∃ w, V.atPair N w b ∧ ∀ t, V.mem t U → ∀ {G : Set V.obj} (h : Generic O G),
      t ∈ G → h.name w = h.name (V.app F t) := by
  obtain ⟨x,⟨p,l,e⟩,_⟩ := raw
  obtain ⟨y,m,s,h₀⟩ := (pool.2 _).mp e
  obtain ⟨G,h,_⟩ := generate O hb
  obtain ⟨W⟩ := stock_exists (extension M h)
  obtain ⟨Z⟩ := triple_presentation W
  obtain ⟨k,χ,z⟩ := large_pool M h ord st m W Z (value_single M h d s W Z)
  have sy := s
  obtain ⟨_,_,_,_,r⟩ := s
  obtain ⟨K,sm,c⟩ := cone_set M z r m h₀ ((M.edge _ _).mp l)
  obtain ⟨w,sw,e₀⟩ := stitch_small z sm m M.edges U F
  have good (t) (i : V.mem t U) {G} (g : Generic O G) (v : t ∈ G) :
      g.mem (g.name (V.app F t)) (g.name y) := by
    obtain ⟨A⟩ := stock_exists (extension M g)
    obtain ⟨L⟩ := triple_presentation A
    have q := pooled M g pool L.carrier
      (fun _ _ _ a b c => value_single M g d ⟨_,_,a,b,c⟩ A L)
    rw [value_single M g d sy A L,←q]
    exact (satisfaction M g (.mem 0 1) (push (V.app F t) (V.env N))).mpr ⟨_,v,ok t i⟩
  have eq (t) (i : V.mem t U) {G} (g : Generic O G) (v : t ∈ G) :=
    patch_value M g j f₀ c e₀ v i (good t i g v)
  obtain ⟨w',a',k',d'⟩ := graft M z d sy m sw sm c hb (by
    intro G g i
    obtain ⟨t,t₀,t₁⟩ := selected M g i j
    rw [eq t t₁ g t₀]
    exact good t t₁ g t₀)
  exact ⟨w,(pool.2 _).mpr ⟨_,a',k',d'⟩,fun t i => eq t i⟩

end IU13B2.Dyadic.InternalTree.Rise
