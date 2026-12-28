import RelayObserveEqual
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

theorem read_direct (it : Iteration V P L S D)
    (z : readsSlots it (slotRequest false) x q)
    (d : V.atPair q j u) (l : Cut V P j Q)
    (M' : Presentation (internalOrder (cut_order it.orderOn l)))
    (b : Generic (internalOrder (cut_order it.orderOn l)) I)
    (M : Presentation O) (g : Generic O G)
    (toB : reveals V G I) (toG : reveals V I G)
    {W : Stock (extension M g)} {W' : Stock (extension M' b)}
    (r : DyadicTables T D₀ i M g W) (t : DyadicTables S D j M' b W')
    (p₀ : graphCS V p) (i₀ : V.Ordinal i) (e₀ : V.atPair p i w)
    (h : permitted V T i G w) (clock : V.atPair f i j) (one : ∀ y, V.atPair f y j → y = i)
    (s : Cut V X i M.carrier) (y : (checkInclusion M' b).j V.omegaTwo = (extension M' b).omegaTwo)
    (key : b.name x = (extension M' b).ordered (filterObj M' b)
      ((checkInclusion M' b).j (packets V X f p)))
    (eq : G = recoverAt M M' f i b) :
    let e := checkInclusion M' b
    ∃ H, Visible e H G ∧ interpret (extension M' b) H (e.j w) = b.name u := by
  intro e
  let E := extension M' b
  obtain ⟨H,v,c⟩ := ledger (ordinal_up e i₀) (e.j X) (filterObj M' b) (e.j f)
  obtain ⟨A,k⟩ := cut_exists E H (e.j i)
  have o := ordinal_up e i₀
  have sub : E.sub A (e.j M.carrier) := by
    intro z l₀
    obtain ⟨a₀,a₁⟩ := (k _).mp l₀
    exact (cut_image e s _).mpr ⟨v _ a₀,a₁⟩
  have ca := c.truncate o (fun _ => id) (cut_image e s) k
    (show observerAgreement E (e.j f) (e.j i) (filterObj M' b) (filterObj M' b) from
       fun _ _ _ _ _ => Iff.rfl)
  have vis : Visible e A G := by
    intro y₀
    rw [k]
    constructor
    · rintro ⟨m,o⟩
      obtain ⟨p',b₀,rfl⟩ := (e.members _ _).mp (v _ m)
      refine ⟨p',?_,rfl⟩
      rw [eq]
      exact ⟨(s _).mpr ⟨b₀,(early_image e).mp o⟩,_,sub,ca,(k _).mpr ⟨m,o⟩⟩
    rintro ⟨p',b₀,rfl⟩
    rw [eq] at b₀
    have o := (early_image e).mpr ((s _).mp b₀.1).2
    exact (k _).mp ((recorded_iff (ordinal_up e i₀) sub ca o).mp b₀.2)
  have fk : fetchParam false E (filterObj M' b) (e.j (packets V X f p))
      (packets E (e.j X) (e.j f) (e.j p)) := by
    change e.j (packets V X f p) = _
    unfold packets
    rw [e.ordered,e.ordered]
  obtain ⟨n,h₀,b₀⟩ := observed_permitted M g M' b toB toG vis r t h
  have uq (a) (j₀ : E.atPair (e.j f) a (e.j j)) : a = e.j i := by
    obtain ⟨r₀,c₀,t₀,rfl,h₁⟩ := old_entries e j₀
    obtain rfl := e.inj _ _ h₁
    exact congrArg e.j (one _ t₀)
  have ok := request_output it z d l M' b key fk ((e.graph _ _ _).mpr clock)
    ((e.graph _ _ _).mpr e₀) v c (ordinal_up e i₀) uq (lift_support e y p₀)
    ⟨n,h₀,(readsBefore.only k).mpr b₀⟩
  exact ⟨_,vis,(readsBefore.only k).mp ok⟩

end IU13B2.Dyadic.InternalTree.Loom
