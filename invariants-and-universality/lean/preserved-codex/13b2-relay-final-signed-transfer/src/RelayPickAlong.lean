import RelayPickMatrix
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

def readJoint (d : Cross.Stage V P L T D₀ X Y i) (I : Set V.obj)
    {J₀ : Set V.obj} (m : Generic (internalOrder (cut_order d.it.orderOn d.left)) J₀)
    (W : Stock (extension d.site m)) :=
  {x | ∃ p ∈ I, ∃ v, V.atPair p i v ∧ Refines (tripleOrder W) (m.name v) x}

theorem newRows.equal (k : newRows d U B R f A τ K)
    (g : Generic (internalOrder d.it.orderOn) G)
    {J₀ : Set V.obj} (m : Generic (internalOrder (cut_order d.it.orderOn d.left)) J₀)
    (v : Visible (checkInclusion d.site m) (m.name τ) (ownFilter V U f I))
    (w : segment V G X = J₀) (W : Stock (extension d.site m)) :
    projectedHit V K G = raisedFilter V U A R i I (extension d.site m)
      (localValue (checkInclusion d.site m) (m.name τ) f) (readJoint d (segment V G Y) m W) := by
  subst J₀
  exact k.2 g I v W

theorem newRows.along [Countable V.obj] (k : newRows d U B R f A τ K)
    (g : Generic (internalOrder d.it.orderOn) G)
    (v : Visible (checkInclusion d.site (d.before g)) ((d.before g).name τ) (ownFilter V U f I))
    {W : Stock (d.world g)} (m : DyadicTables T D₀ i d.site (d.before g) W)
    {F : Set (d.world g).obj} (w : Generic (tripleOrder W) F) :
    ∃ G', Generic (internalOrder d.it.orderOn) G' ∧ segment V G' X = segment V G X ∧
      segment V G' Y = alongClosure d g F ∧
      projectedHit V K G' = raisedFilter V U A R i I (d.world g)
        (localValue (checkInclusion d.site (d.before g)) ((d.before g).name τ) f) F := by
  obtain ⟨G',g',r⟩ := extend_cut d.it d.next d.right (along_generic m w)
  have l := cut_inside d.left d.right (fun _ x => (V.mem_succ _ _).mpr (.inl x))
  have t : segment V G' X = segment V G X := by
    rw [←along_segment m w,←r]
    exact Set.ext fun _ => ⟨fun i => ⟨⟨i.1,l _ i.2⟩,i.2⟩,fun i => ⟨i.1.1,i.2⟩⟩
  refine ⟨G',g',t,r,?_⟩
  rw [k.equal g' (d.before g) v t W,r,show readJoint d (alongClosure d g F) (d.before g) W = F from
    Set.ext fun x => (along_slots m w x).symm]

end IU13B2.Dyadic.InternalTree.Loom
