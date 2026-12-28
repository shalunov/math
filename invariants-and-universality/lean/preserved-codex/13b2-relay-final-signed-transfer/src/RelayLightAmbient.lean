import RelayLightWitness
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
variable {θ ζ : Formula} {Γ : V.obj}

theorem Fixtures.ambient (h : Fixtures V Q L k S)
    (c : Cut V Q i X) (b : Cut V Q (V.succ i) Y)
    (w : Mounted d N₀ Y₀ U₀ S₀) (j : V.mem i J) (q : quickRead V P S J)
    (g : Generic (internalOrder d.it.orderOn) G)
    {W : Stock (d.world g)} {F : Set (d.world g).obj}
    (t : DyadicTables T D₀ i d.site (d.before g) W) (s : Generic (tripleOrder W) F)
    (n₀ : V.mem n V.omega) :
    let e := checkInclusion d.site (d.before g)
    observedBits V S (alongClosure d g F) i n ↔
      ∃ z ∈ F, MarkStem (d.world g) (e.j k) z (e.j n) := by
  intro e
  have u := h.read c b w g
  constructor
  · rintro ⟨p,a,y,i₀,z⟩
    obtain ⟨x,l⟩ := h.slot ((b _).mp a.1).1 ((b _).mp i₀.1).1 d.here n₀ z
    obtain ⟨r,f⟩ := along_fiber g t s a l
    refine ⟨_,f,(u _ _ r _ n₀).mpr ⟨_,?_,z⟩⟩
    rw [←along_segment t s]
    have v := ((d.right _).mp i₀.1).1
    exact ⟨i₀,(d.left _).mpr ⟨v,(q _ j _ n₀ _ ((d.right _).mp a.1).1 _ v z).1⟩⟩
  rintro ⟨z,f,r⟩
  obtain ⟨p,a,x,l,m⟩ := (along_slots t s _).mp f
  obtain ⟨y,y₀,v⟩ := (u _ _ (along_fiber g t s a l).1 _ n₀).mp (mark_step m r)
  rw [←along_segment t s] at y₀
  exact ⟨p,a,_,y₀.1,v⟩

end IU13B2.Dyadic.InternalTree.Loom
