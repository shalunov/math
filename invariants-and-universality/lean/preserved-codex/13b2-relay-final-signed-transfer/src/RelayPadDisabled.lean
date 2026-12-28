import RelayPadCells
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

theorem given_pair {o : OrderOn V P L} (M : Presentation (internalOrder o))
    (g : Generic (internalOrder o) G) (h : p ∈ G) (k : q ∈ G) (w : Wire V B a n p q) :
    let e := checkInclusion M g
    ByWitness (extension M g) (e.j B) (filterObj M g) (e.j a) (e.j n) := by
  intro e
  exact wire_filter.mpr ⟨e.j p,(filter_mem M g _).mpr ⟨_,h,rfl⟩,e.j q,
    (filter_mem M g _).mpr ⟨_,k,rfl⟩,(wire_up e _ _ _ _ _).mpr w⟩

theorem exposedTape.disabled [Countable V.obj]
    {sys : System V P L T D₀ φ ψ} {c : Cut V P J Q}
    {M : Presentation (internalOrder (cut_order sys.iter.orderOn c))} {r : GraphReader V}
    (u : exposedTape sys c M r) (d : hardware V J r) (v : readsGraph M r Q₀ R₀ p q τ)
    (l : V.atPair r.listing i a) (m : V.mem n V.omega) (h : ¬ V.mem a J) :
    ¬ enabledCell V Q L V.omegaTwo r.observer r.listing i n := by
  rintro ⟨b,j,l',p',p₁,q',q₁,w,t,t₀,t₁,t₂⟩
  obtain ⟨_,s,_⟩ := d.listing
  have eq := (map_at s l').symm.trans (map_at s l)
  subst b
  obtain ⟨G,g,i₀⟩ := generate (internalOrder (cut_order sys.iter.orderOn c)) (p := t) t₀
  have x := g.weaker _ i₀ p' ⟨t₀,p₁,t₁⟩
  have y := g.weaker _ i₀ q' ⟨t₀,q₁,t₂⟩
  obtain ⟨t',l₀⟩ := (v.2.2 g).2.1
  obtain ⟨Z,f,_,k,_⟩ := u g t' l₀
  let e := checkInclusion M g
  have n₀ := (digit e _).mpr ⟨_,m,rfl⟩
  have b := (f.2 _ ((e.mem _ _).mpr j) _).mpr ⟨n₀,given_pair M g x y w⟩
  rw [k _ j h] at b
  exact (extension M g).laws.empty_spec _ b

noncomputable def fullQueries := (ciHas 27 0).choose :: signalQueries

end IU13B2.Dyadic.InternalTree.Loom
