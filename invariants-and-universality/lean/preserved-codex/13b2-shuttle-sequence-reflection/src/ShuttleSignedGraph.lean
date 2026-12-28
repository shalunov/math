import ShuttleBitLinks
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

variable {K₀ J₀ : V.obj} {t' Y' : E.obj}
variable (b' : NetworkPins V U A f i Z X R K₀ J₀)

theorem assignments (a : NetworkPins V U A f i Z X R K₀ J₀) (e : Inclusion V E)
    (F : E.obj) (m : E.sub F (e.j X)) :
    Solved E (e.j X) (e.j R) (e.j K₀) (e.j J₀) F ↔
      (∀ x, V.mem x U → (V.mem x Z ↔ E.mem (e.j (mask V x i)) F)) ∧
      ∀ p, V.mem p X → (E.mem (e.j p) F ↔
        ¬ ∃ q, V.mem q X ∧ V.atPair R p q ∧ E.mem (e.j q) F) := by
  constructor
  · intro s
    constructor
    · intro x u
      have h := a.all.cell u a.band.root
      have r : Pins V U i V.one (mask V x i) x := ⟨u,_,rfl,rfl⟩
      constructor
      · intro l
        rcases s.2 _ ((e.mem _ _).mpr h) with z|z
        · exact z
        exact (z.1 ((e.mem _ _).mpr ((a.yes _).mpr ⟨h,_,r,l⟩))).elim
      intro z
      exact Classical.byContradiction fun l =>
        (s.1.2 _ z).1 ((e.mem _ _).mpr ((a.no _).mpr ⟨h,_,r,l⟩))
    intro p u
    constructor
    · rintro l ⟨q,_,d,k⟩
      exact (s.1.2 _ l).2 ⟨_,k,(e.graph _ _ _).mpr d⟩
    intro l
    rcases s.2 _ ((e.mem _ _).mpr u) with h|⟨_,y,k,d⟩
    · exact h
    obtain ⟨q,b,rfl⟩ := (e.members _ _).mp (m _ k)
    exact (l ⟨_,b,(e.graph _ _ _).mp d,k⟩).elim
  rintro ⟨u,v⟩
  refine ⟨⟨m,?_⟩,?_⟩
  · intro y l
    obtain ⟨p,b,rfl⟩ := (e.members _ _).mp (m _ l)
    constructor
    · intro h
      obtain ⟨_,x,⟨r,_,rfl,rfl⟩,n⟩ := (a.no _).mp ((e.mem _ _).mp h)
      exact n ((u _ r).mpr l)
    rintro ⟨z,g,k⟩
    obtain ⟨q,c,rfl⟩ := (e.members _ _).mp (m _ g)
    exact (v _ b).mp l ⟨_,c,(e.graph _ _ _).mp k,g⟩
  intro y h
  obtain ⟨p,b,rfl⟩ := (e.members _ _).mp h
  by_cases l : E.mem (e.j p) F
  · exact .inl l
  obtain ⟨q,_,d,k⟩ := not_not.mp (mt (v _ b).mpr l)
  refine .inr ⟨?_,_,k,(e.graph _ _ _).mpr d⟩
  intro z
  obtain ⟨_,x,⟨r,_,rfl,rfl⟩,n⟩ := (a.yes _).mp ((e.mem _ _).mp z)
  exact l ((u _ r).mp n)

end IU13B2.Dyadic.InternalTree.Loom
