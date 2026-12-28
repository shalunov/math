import RelayBenchIdentity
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

theorem Serviced.over_section [Countable V.obj] (h : Serviced V U J B R)
    (e₀ : ∀ x, V.mem x U → V.app f x = x)
    (b : V.mem π U) (z : Grid V π)
    (j : V.mem J V.omegaTwo) (i₀ : V.mem i J)
    (c : Cut V B i A) (l : Cut V B (V.succ i) C₀)
    (u : oldSupply V U C₀ H) (w : quickRead V B Z J)
    (m : Fixtures V Q L k S)
    (x : Cut V Q i X) (y : Cut V Q (V.succ i) Y)
    (o : Mounted d N₀ Y₀ U₀ S₀) (r₀ : quickRead V P S J)
    (g : Generic (internalOrder d.it.orderOn) G)
    (v : Visible (checkInclusion d.site (d.before g)) ((d.before g).name τ) (ownFilter V U f I))
    (a : LocalFilter V A R U I) (n : V.mem q C₀) (p : Bank13B2.Prefix V q i r) (r₁ : r ∈ I)
    {W : Stock (d.world g)} (t : DyadicTables T D₀ i d.site (d.before g) W)
    (test : let e := checkInclusion d.site (d.before g)
            let E := d.world g
            ∀ L' D, edgeCut V R A L' → forcingPair E (e.j U) D (e.j A) (e.j L') ((d.before g).name τ) →
              verifiedSection E D (e.j π) E.omega E.empty (e.j i) (e.j A) (e.j C₀)
                (e.j R) (e.j Z) (e.j k) ((d.before g).name τ) (e.j H)) :
    ∃ F, Generic (tripleOrder W) F ∧
      feasibleAt V U A C₀ R Z S i q I (rereadBy d g U C₀ R f τ I F) (alongClosure d g F) := by
  rw [literal_filter e₀ a] at v
  obtain ⟨R',D,_,_,_,_,_,r',a',b',m',o'⟩ := h.projection i₀ c b z d.site (d.before g) a v W
  obtain ⟨L',s,k',e'⟩ := (test R' D r' a').locate m' b'
  obtain ⟨y',z'⟩ := h.recover i₀ l v u m' b' s k' e'
  have : Countable (d.world g).obj := extension_countable d.site (d.before g)
  have j' := next_within j i₀
  obtain ⟨F,g',w',a₀,a₁,a₂⟩ := h.returned i₀ c j' l a v a' m' b' o' y' n p r₁
  refine ⟨_,g',?_⟩
  erw [rereadBy,same_evaluation e₀ (checkInclusion d.site (d.before g)) ((d.before g).name τ) R C₀ i I F]
  exact ⟨a₀,a₁,a₂,fun n n₀ =>
    (z'.watch h i₀ c j' l w m' b' v g' w' a₁ n₀).trans
      (m.ambient x y o i₀ r₀ g t g' n₀).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
