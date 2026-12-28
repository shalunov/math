import RelayPushRoot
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

theorem push_generic [Countable V.obj] (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (W : Stock V)
    (g : Generic (internalOrder (cut_order s.it.orderOn s.right)) (segment V G R₀)) :
    Generic (tripleOrder W) (rootPush V Q₀ R₀ G) := by
  obtain ⟨M⟩ := triple_presentation W
  obtain ⟨u,v,c⟩ := root_table s m W
  have n := root_push_nonempty s m g
  apply meets_generic M
  refine ⟨?_,n,?_,?_,?_⟩
  · rintro x ⟨p,i,a⟩
    exact (M.valid _).mpr (v _ _ i.2 a)
  · rintro x y ⟨p,i,a⟩ j t
    obtain ⟨q,l,b⟩ := u _ ((M.valid _).mp j)
    exact ⟨q,g.weaker _ i _ ⟨i.2,l,(c _ _ _ _ i.2 l a b).mpr ((M.edge _ _).mp t)⟩,b⟩
  · rintro x y ⟨p,i,a⟩ ⟨q,j,b⟩
    obtain ⟨r,t,f,k⟩ := g.directed _ i _ j
    obtain ⟨z,l⟩ := root_order s t.2 i.2 f.2.2 a
    exact ⟨z,⟨r,t,l⟩,(M.edge _ _).mpr ((c _ _ _ _ t.2 i.2 l a).mp f.2.2),
      (M.edge _ _).mpr ((c _ _ _ _ t.2 j.2 l b).mp k.2.2)⟩
  intro D d
  obtain ⟨a,h⟩ := root_rel V Q₀ R₀ D
  obtain ⟨B,l⟩ := V.cut R₀ (push D (V.env a))
    (fun e => ∃ x, V.mem x (e 1) ∧ V.atPair (e 2) (e 0) x) (by int16410)
  change ∀ p, V.mem p B ↔ V.mem p R₀ ∧ ∃ x, V.mem x D ∧ V.atPair a p x at l
  have y : DenseOn V R₀ L B := by
    refine ⟨fun _ i => ((l _).mp i).1,?_⟩
    intro p i
    obtain ⟨x,j,below⟩ : ∃ x, V.mem x M.carrier ∧
        ∀ q t, V.mem q R₀ → rootSlot V Q₀ q t → V.atPair M.edges t x → V.atPair L q p := by
      by_cases b : ∃ x, rootSlot V Q₀ p x
      · obtain ⟨x,k⟩ := b
        exact ⟨x,(M.valid _).mpr (v _ _ i k),fun _ _ r z e =>
          (c _ _ _ _ r i z k).mpr ((M.edge _ _).mp e)⟩
      obtain ⟨x,q,t,k⟩ := n
      exact ⟨x,(M.valid _).mpr (v _ _ t.2 k),fun _ _ r _ _ => empty_slot s i r b⟩
    obtain ⟨t,k,b⟩ := d.2 x j
    obtain ⟨q,r,f⟩ := u _ ((M.valid _).mp (d.1 _ k))
    exact ⟨q,(l _).mpr ⟨r,t,k,(h.2 _ _ r k).mpr f⟩,below q t r f b⟩
  obtain ⟨p,b,k⟩ := ((meeting_iff _).mp g).meets B y
  obtain ⟨j,x,r,t⟩ := (l _).mp b
  exact ⟨x,r,p,k,(h.2 _ _ j r).mp t⟩

end IU13B2.Dyadic.InternalTree.Loom
