import RelayPickLocal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}


def grants (V : ZFCModel.{0}) (Ω P L U B R Z S j A C N K F q : V.obj) :=
  necessary V P L q (fullRequest V Ω U B R Z S j A C N K F)

theorem grants.below (a : grants V Ω P L U B R Z S j A C₀ N K F p)
    (u : V.mem p P) (v : V.mem q P) (d : V.atPair L q p) :
    grants V Ω P L U B R Z S j A C₀ N K F q :=
  fun _ _ g h => a _ _ g (g.weaker _ h _ ⟨v,u,d⟩)

theorem fullRequest.find [Countable V.obj]
    (it : Iteration V P L T D₀) (c : Cut V P i X) (d : Cut V P (V.succ i) Y)
    (j : V.mem J V.omegaTwo) (m : V.mem i J) (a : quickRead V P S J)
    (w : boundedRows V B Y N) (v : boundedRows V B Y K) (l : boundedRows V B Y F)
    (g : Generic (internalOrder it.orderOn) G) (x : t ∈ segment V G X)
    (b : p ∈ G) (b' : V.atPair p i u)
    (r : fullRequest V V.omega U B R Z S (V.succ i) A C₀ N K F G) :
    ∃ y q z, V.mem y X ∧ V.atPair L y t ∧ V.mem q Y ∧ Bank13B2.Prefix V q i y ∧
      V.atPair q i z ∧ grants V V.omega P L U B R Z S (V.succ i) A C₀ N K F q := by
  have i₀ := V.laws.omegaTwo_spec.1.1.1 _ j _ m
  have k := next_coord i₀
  have s : V.sub (V.succ i) J := fun _ z => ((V.mem_succ _ _).mp z).elim
    ((ord_mem V.laws.omegaTwo_spec.1.1 j).1 _ m _) (fun z' => z'.symm ▸ m)
  obtain ⟨e,h,f⟩ := r.stamp it.orderOn g
  obtain ⟨u',t',f',d'⟩ := g.directed _ h _ x.1
  obtain ⟨p',p₀,n,q₀⟩ := g.directed _ t' _ b
  have p₁ := g.valid _ p₀
  obtain ⟨z,z₀,_⟩ := (it.order _ _ p₁ (g.valid _ b)).mp q₀.2.2 i u b'
  obtain ⟨q,pr⟩ := prefix_exists V p' (V.succ i)
  obtain ⟨y,py⟩ := prefix_exists V p' i
  obtain ⟨y₀,_,e₀,_⟩ := it.projections.restrict _ i₀ _ _ p₁ py
  have h' := (c _).mp x.2
  have d₀ := (it.projections.restrict _ k _ _ p₁ pr).1
  have a₀ : grants V V.omega P L U B R Z S (V.succ i) A C₀ N K F e := f
  exact ⟨y,q,z,(c _).mpr ⟨y₀,prefix_early py⟩,e₀ _ h'.1 h'.2 (n.trans d').2.2,
    (d _).mpr ⟨d₀,prefix_early pr⟩,
    below_prefix (fun _ i => (V.mem_succ _ _).mpr (.inl i)) pr py,
    (restrict_pair pr _ _).mpr ⟨z₀,(V.mem_succ _ _).mpr (.inr rfl)⟩,
    fullRequest.project it d k s a w v l p₁ pr (a₀.below (g.valid _ h) p₁ (n.trans f').2.2)⟩

end IU13B2.Dyadic.InternalTree.Loom
