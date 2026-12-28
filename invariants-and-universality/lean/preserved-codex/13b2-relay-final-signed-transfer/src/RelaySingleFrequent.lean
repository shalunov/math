import RelaySingleRaised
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

variable {d : Cross.Stage V P L T D₀ X Y i}

theorem Serviced.frequent [Countable V.obj] (h : Serviced V U J B R)
    (o : Mounted d N₀ Y₀ U₀ S₀)
    (j : V.mem J V.omegaTwo) (m : V.mem i J) (a : quickRead V P S J)
    (k : Cut V B i A) (l : Cut V B (V.succ i) C₀)
    (y : newRows d U B R f C₀ τ K) (n : namesRows V U f X N τ)
    (w : posted V V.omega P L U B R Z S i A X b N F)
    (good : ∀ {G}, ∀ g : Generic (internalOrder d.it.orderOn) G,
      ∀ I, Visible (checkInclusion d.site (d.before g)) ((d.before g).name τ) (ownFilter V U f I) →
      LocalFilter V A R U I → ∀ q, V.mem q C₀ → ∀ r, Bank13B2.Prefix V q i r → r ∈ I →
      ∀ W : Stock (d.world g), DyadicTables T D₀ i d.site (d.before g) W →
        ∃ H, Generic (tripleOrder W) H ∧
          feasibleAt V U A C₀ R Z S i q I (rereadBy d g U C₀ R f τ I H) (alongClosure d g H)) :
    frequent V P L U B R Z S i A C₀ X N K F b := by
  intro t t₀ tb
  obtain ⟨G,g,gt⟩ := generate (internalOrder d.it.orderOn) ((d.left _).mp t₀).1
  obtain ⟨b₀,nw,fw,z⟩ := w
  have r := z d.it.orderOn G g (g.weaker _ gt _ ⟨g.valid _ gt,((d.left _).mp b₀).1,tb⟩)
  obtain ⟨p,p₀,_,u,_⟩ := r.1.2.1
  obtain ⟨q,bq⟩ := prefix_exists V p (V.succ i)
  obtain ⟨x,bx⟩ := prefix_exists V p i
  have c := (h.before (next_within j m) l p₀ bq).1
  have v := before_visible (d := d) (G := G) (nw.domain (h.transitive _ h.carrier)) n (d.before g)
  obtain ⟨W⟩ := stock_exists (d.world g)
  obtain ⟨_,_,_,z',_⟩ := o.evaluated g W
  obtain ⟨H,o',s⟩ := good g _ v r.1.1 q c x
    (below_prefix (fun _ y => (V.mem_succ _ _).mpr (.inl y)) bq bx) (r.1.2.2 p u _ bx) W z'
  exact y.realize j m a k l g v r nw fw u bq ⟨gt,t₀⟩ z' o' s

end IU13B2.Dyadic.InternalTree.Loom
