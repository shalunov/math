import RelayObserveSlot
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

theorem recorded_filter (M : Presentation O) (M' : Presentation O') (b : Generic O' I)
    (s : Cut V X i M.carrier) (o : V.Ordinal i)
    (z : G = recoverAt M M' f i b) :
    let e := checkInclusion M' b
    let E := extension M' b
    ∃ H A, E.sub H (e.j X) ∧ followsTo E (e.j X) (filterObj M' b) (e.j f) H (e.j i) ∧
      Cut E H (e.j i) A ∧ Visible e A G := by
  intro e E
  obtain ⟨H,v,c⟩ := ledger (ordinal_up e o) (e.j X) (filterObj M' b) (e.j f)
  obtain ⟨A,k⟩ := cut_exists E H (e.j i)
  have sub : E.sub A (e.j M.carrier) := by
    intro y h
    obtain ⟨a₀,a₁⟩ := (k _).mp h
    exact (cut_image e s _).mpr ⟨v _ a₀,a₁⟩
  have ca := c.truncate (ordinal_up e o) (fun _ => id) (cut_image e s) k
    (show observerAgreement E (e.j f) (e.j i) (filterObj M' b) (filterObj M' b)
      from fun _ _ _ _ _ => Iff.rfl)
  refine ⟨H,A,v,c,k,?_⟩
  intro y
  rw [k]
  constructor
  · rintro ⟨m,o'⟩
    obtain ⟨p,b₀,rfl⟩ := (e.members _ _).mp (v _ m)
    refine ⟨p,?_,rfl⟩
    rw [z]
    exact ⟨(s _).mpr ⟨b₀,(early_image e).mp o'⟩,_,sub,ca,(k _).mpr ⟨m,o'⟩⟩
  rintro ⟨p,b₀,rfl⟩
  rw [z] at b₀
  have y₀ := (early_image e).mpr ((s _).mp b₀.1).2
  exact (k _).mp ((recorded_iff (ordinal_up e o) sub ca y₀).mp b₀.2)

theorem recovered_name (M : Presentation O) (g : Generic O G)
    (M' : Presentation O') (b : Generic O' I)
    (s : Cut V X i M.carrier) (o : V.Ordinal i) (z : G = recoverAt M M' f i b)
    (u : reveals V G I) (v : reveals V I G)
    {W : Stock (extension M g)} {W' : Stock (extension M' b)}
    (r : DyadicTables T D₀ i M g W) (t : DyadicTables S D j M' b W')
    (l : permitted V T i G w) :
    let e := checkInclusion M' b
    let E := extension M' b
    ∃ H A n, E.sub H (e.j X) ∧ followsTo E (e.j X) (filterObj M' b) (e.j f) H (e.j i) ∧
      Cut E H (e.j i) A ∧ Visible e A G ∧ permitted V S j I n ∧
      interpret E A (e.j w) = b.name n := by
  obtain ⟨H,A,m,c,k,d⟩ := recorded_filter M M' b s o z
  obtain ⟨n,h,y⟩ := observed_permitted M g M' b u v d r t l
  exact ⟨H,A,n,m,c,k,d,h,y⟩

end IU13B2.Dyadic.InternalTree.Loom
