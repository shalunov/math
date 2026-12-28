import RelayFilterQueries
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

theorem face_trace (s : Cross.Stage V P L T D₀ Q R a)
    (g : Generic (internalOrder s.it.orderOn) G) {X : (s.world g).obj}
    (w : Residual V R a (segment V G Q) (checkInclusion s.site (s.before g)) X)
    (W : Stock (s.world g)) (tab : DyadicTables T D₀ a s.site (s.before g) W)
    (B : Presentation (tripleOrder W)) :
    let e := checkInclusion s.site (s.before g)
    let Z := imageFilter e (segment V G R)
    (∀ p, p ∈ Z ↔ (s.world g).mem p X ∧
       ∀ y, (s.world g).mem y B.carrier → face s g p y → y ∈ s.active g W) ∧
    ∀ y, y ∈ s.active g W ↔ (s.world g).mem y B.carrier ∧
       ∃ p ∈ Z, ∃ x, (s.world g).mem x B.carrier ∧ face s g p x ∧
          (s.world g).atPair B.edges x y := by
  intro e Z
  have i (p) (m : p ∈ segment V G R) : (s.world g).mem (e.j p) X := by
    obtain ⟨x,d⟩ := prefix_exists V p a
    exact (w.old _).mpr ⟨m.2,x,s.restrict_mem g m d,d⟩
  constructor
  · intro p
    constructor
    · rintro ⟨q,k,rfl⟩
      refine ⟨i q k,?_⟩
      intro y _ l
      obtain ⟨z,v,⟨_,b,_⟩,u,rfl⟩ := (face_iff s g w).mp ⟨i q k,l⟩
      obtain rfl := e.inj _ _ u
      exact s.active_name g W tab k b
    rintro ⟨k,r⟩
    obtain ⟨x,⟨m,z,b,d⟩,rfl⟩ := (w _).mp k
    apply (image_entry e _ _).mpr
    refine (s.successor_test g W tab m d).mpr ⟨b,?_⟩
    intro v t
    have h : Fiber V a R (segment V G Q) x v := ⟨m,t,z,b,d⟩
    exact r _ ((B.valid _).mpr (tab.names _ (Rise.permit s h)))
      ((face_iff s g w).mpr ⟨x,v,h,rfl,rfl⟩).2
  intro y
  constructor
  · rintro ⟨p,m,v,t,r⟩
    obtain ⟨q,d⟩ := prefix_exists V p a
    exact ⟨(B.valid _).mpr r.2.1,_,(image_entry e _ _).mpr m,_,(B.valid _).mpr r.1,
      ((face_iff s g w).mpr ⟨p,v,⟨m.2,t,q,s.restrict_mem g m d,d⟩,rfl,rfl⟩).2,
      (B.edge _ _).mpr r⟩
  rintro ⟨_,_,⟨q,m,rfl⟩,x,_,l,r⟩
  obtain ⟨p,v,b,h,rfl⟩ := (face_iff s g w).mp ⟨i q m,l⟩
  obtain rfl := e.inj _ _ h
  exact ⟨p,m,v,b.2.1,(B.edge _ _).mp r⟩

end IU13B2.Dyadic.InternalTree.Loom
