import RelaySlotCut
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

theorem ground_roster (e : Inclusion V E)
    (o : e.j V.omegaOne = E.omegaOne) (t : e.j V.omegaTwo = E.omegaTwo)
    {q : E.obj} (h : graphCS E q) (m : early E q (e.j i)) :
    ∃ S, V.sub S i ∧ Count V S ∧ ∀ y, support E q y → ∃ x, V.mem x S ∧ e.j x = y := by
  obtain ⟨_,_,B,b,c,u⟩ := h
  obtain ⟨X,r,v,w⟩ := support_cover e o t b c
  obtain ⟨S,s⟩ := V.cut X (V.env i) (fun y => V.mem (y 0) (y 1)) (by int16410)
  refine ⟨S,fun _ l => ((s _).mp l).2,
    ZFCModel.trans (sub_bound (fun _ l => ((s _).mp l).1)) v,?_⟩
  intro y k
  obtain ⟨x,z,rfl⟩ := (e.members _ _).mp (w _ (u _ k))
  exact ⟨_,(s _).mpr ⟨z,(e.mem _ _).mp (m _ k)⟩,rfl⟩

theorem MatchedEnds.back [Countable V.obj] (d : MatchedEnds V a f i j)
    (sys : System V P L T D₀ φ ψ) (c : Cut V P a Q) (b : Cut V P j R)
    (h : Generic (internalOrder (cut_order sys.iter.orderOn c)) G)
    (s : V.sub S i) (u : Count V S) (θ : Formula) (x : V.obj) :
    ∃ p, InFibre V R a G p ∧ Bank13B2.Prefix V p a V.empty ∧
      (∀ y, V.mem y V.omegaTwo → (support V p (V.app f y) ↔ V.mem y S)) ∧
       ∀ y v, V.atPair p y v → slotFamily V P L T V.empty θ x y v := by
  obtain ⟨B,m,w,n,k⟩ := d.supports s u
  have l : V.sub B V.omegaTwo := fun _ v => d.long _ (m _ v)
  obtain ⟨p,p₀,i₀,z⟩ := slot_condition sys l w θ x
  have pref : Bank13B2.Prefix V p a V.empty := by
    intro t
    constructor
    · intro r
      exact (V.laws.empty_spec _ r).elim
    rintro ⟨r,y,v,rfl,m₀⟩
    exact (n y ((i₀ y).mp ⟨v,r⟩) m₀).elim
  have p₁ := (b _).mpr ⟨p₀,fun _ m₀ => m _ ((i₀ _).mp m₀)⟩
  obtain ⟨r,i₁⟩ := (to_meets (Cross.graph _) h).inhabited
  have blankG : V.empty ∈ G :=
    h.weaker _ i₁ _ ⟨h.valid _ i₁,blank_at sys.iter c,at_blank sys.iter ((c _).mp (h.valid _ i₁)).1⟩
  exact ⟨p,⟨p₁,_,blankG,pref⟩,pref,fun y v => (i₀ _).trans (k y v),z⟩

end IU13B2.Dyadic.InternalTree.Loom
