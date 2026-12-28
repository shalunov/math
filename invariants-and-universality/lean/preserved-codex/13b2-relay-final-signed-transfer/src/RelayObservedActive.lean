import RelayConcreteIteration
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

theorem observed_active (s : Cross.Stage V P L T D₀ Q R a)
    (b : Generic (internalOrder s.it.orderOn) G) (W : Stock (s.world b))
    (law : DyadicTables T D₀ a s.site (s.before b) W) (ι : Inclusion (s.world b) E)
    (r : Visible ι G₀ (imageFilter (checkInclusion s.site (s.before b)) G))
    (x : (s.world b).obj)
    (h : observedAt E G₀ (ι.j ((checkInclusion s.site (s.before b)).j a)) (ι.j x)) :
    x ∈ s.active b W := by
  let m := checkInclusion s.site (s.before b)
  let u := nestedInclusion m ι
  have k := visible_old m ι r
  have p : Visible u (ι.j (filterObj s.site (s.before b))) (segment V G Q) := by
    intro z
    refine (ι.members _ _).trans ?_
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨w,rw,rfl⟩ := (filter_mem s.site (s.before b) _).mp hv
      exact ⟨w,rw,rfl⟩
    rintro ⟨v,hv,rfl⟩
    exact ⟨_,(filter_mem s.site (s.before b) _).mpr ⟨v,hv,rfl⟩,rfl⟩
  have c := visible_cut u k p (fun _ n => b.valid _ n) s.left
  obtain ⟨y,v,n,t,z⟩ := h
  obtain ⟨q,j,rfl⟩ := (k _).mp n
  obtain ⟨v₀,rfl⟩ := original_end u t
  apply (observed_source s b W law _).mpr
  refine ⟨q,j,v₀,(u.graph _ _ _).mp t,ι.inj _ _ ?_⟩
  exact (congrArg ι.j (interpret_name s.site (s.before b) v₀).symm).trans
    ((interpret_lift ι _ _).trans ((readsBefore.only c).mp z))

end IU13B2.Dyadic.InternalTree.Loom
