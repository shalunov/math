import RelayOffsetOnto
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

theorem Offset.absolute (d : Offset V a f) (e : Inclusion V E) (t : e.j V.omegaTwo = E.omegaTwo) :
    Offset E (e.j a) (e.j f) := by
  have m := lift_map e d.map
  have k (x) (i : V.mem x V.omegaTwo) :
      E.app (e.j f) (e.j x) = e.j (V.app f x) := map_at m ((e.graph _ _ _).mpr (d.map.2 _ i).2)
  refine ⟨t ▸ (e.mem _ _).mpr d.start,by rwa [t] at m,?_⟩
  intro y j z
  rw [← t] at j
  obtain ⟨x,i,rfl⟩ := (e.members _ _).mp j
  rw [k _ i,e.members,e.members]
  constructor
  · rintro ⟨b,u,rfl⟩
    rcases (d.row _ i b).mp u with l|⟨q,r,rfl⟩
    · exact .inl ⟨b,l,rfl⟩
    exact .inr ⟨e.j q,(e.mem _ _).mpr r,k _ (V.laws.omegaTwo_spec.1.1.1 _ i _ r)⟩
  rintro (⟨b,u,rfl⟩|⟨b,u,rfl⟩)
  · exact ⟨b,(d.row x i _).mpr (.inl u),rfl⟩
  obtain ⟨q,r,rfl⟩ := (e.members _ _).mp u
  exact ⟨_,d.strict i r,(k _ (V.laws.omegaTwo_spec.1.1.1 _ i _ r)).symm⟩

theorem Offset.preimage (d : Offset V a f) (c : Count V S) :
    ∃ B, V.sub B V.omegaTwo ∧ Count V B ∧
      ∀ x, V.mem x B ↔ V.mem x V.omegaTwo ∧ V.mem (V.app f x) S := by
  obtain ⟨B,b⟩ := V.cut V.omegaTwo (push S (V.env f))
    (fun e => ∃ y, V.mem y (e 1) ∧ V.atPair (e 2) (e 0) y) (by int16410)
  change ∀ x, V.mem x B ↔ V.mem x V.omegaTwo ∧ ∃ y, V.mem y S ∧ V.atPair f x y at b
  have m : V.sub B V.omegaTwo := fun _ h => ((b _).mp h).1
  have y (x) (i : V.mem x B) : V.mem (V.app f x) S := by
    obtain ⟨_,n,h⟩ := ((b _).mp i).2
    exact (map_at d.map h).symm ▸ n
  obtain ⟨g,u,v⟩ := mapped_subset d.map m
  have sm : V.AtMost B S := by
    refine ⟨g,⟨u.1,fun x q => ⟨(v x q).symm ▸ y x q,(u.2 x q).2⟩⟩,?_⟩
    intro i j r t l
    rw [v _ r,v _ t] at l
    exact d.unique _ _ (m _ r) (m _ t) l
  exact ⟨B,m,ZFCModel.trans sm c,fun x => ⟨fun h => ⟨m _ h,y _ h⟩,fun h =>
    (b _).mpr ⟨h.1,_,h.2,(d.map.2 _ h.1).2⟩⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
