import RelaySupportFirst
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

theorem first_range (m : V.Map f X V.omegaOne) (c : Count V X) :
    ∃ a, V.mem a V.omegaOne ∧ ∀ i, V.mem i X → V.mem (V.app f i) a := by
  obtain ⟨S,d⟩ := V.cut V.omegaOne (V.env f)
    (fun s => ∃ x, V.atPair (s 1) x (s 0)) (by int16410)
  change ∀ i, V.mem i S ↔ V.mem i V.omegaOne ∧ ∃ x, V.atPair f x i at d
  obtain ⟨R,r⟩ := V.relate S X (V.env f) (fun s => V.atPair (s 2) (s 1) (s 0)) (by int16410)
  have sm : V.AtMost S X := by
    apply disjoint_codes r
    · intro i hi
      obtain ⟨x,u⟩ := ((d _).mp hi).2
      exact ⟨x,(pair_domain m u).1,u⟩
    intro _ _ _ _ _ _ h k
    exact (map_at m h).symm.trans (map_at m k)
  obtain ⟨a,i,b⟩ := first_strict (S := S) (fun _ h => ((d _).mp h).1) (ZFCModel.trans sm c)
  exact ⟨a,i,fun x k => b _ ((d _).mpr ⟨(m.2 _ k).1,x,(m.2 _ k).2⟩)⟩

theorem support_cover (e : Inclusion V E)
    (o : e.j V.omegaOne = E.omegaOne) (t : e.j V.omegaTwo = E.omegaTwo)
    {B : E.obj} (d : E.sub B E.omegaTwo) (c : Count E B) :
    ∃ S, V.sub S V.omegaTwo ∧ Count V S ∧ E.sub B (e.j S) := by
  obtain ⟨a,m,h⟩ := strict_bound d (ZFCModel.trans c (count_bound E))
  rw [←t] at m
  obtain ⟨a₀,i,rfl⟩ := (e.members _ _).mp m
  obtain ⟨f,v,n⟩ := ordinal_small i
  obtain ⟨k,k₀,l⟩ := mapped_subset (lift_map e v) h
  rw [o] at k₀
  obtain ⟨b,r,y⟩ := first_range k₀ c
  rw [←o] at r
  obtain ⟨b₀,j,rfl⟩ := (e.members _ _).mp r
  obtain ⟨S,s⟩ := V.cut a₀ (push b₀ (V.env f))
    (fun z => ∃ x, V.mem x (z 1) ∧ V.atPair (z 2) (z 0) x) (by int16410)
  change ∀ x, V.mem x S ↔ V.mem x a₀ ∧ ∃ u, V.mem u b₀ ∧ V.atPair f x u at s
  have sub : V.sub S a₀ := fun _ p => ((s _).mp p).1
  obtain ⟨u,a,b⟩ := mapped_subset v sub
  have bound : V.AtMost S b₀ := by
    refine ⟨u,⟨a.1,fun x p => ⟨?_,(a.2 _ p).2⟩⟩,?_⟩
    · obtain ⟨_,v',q⟩ := ((s _).mp p).2
      rw [b _ p,map_at v q]
      exact v'
    intro x z p q eq
    rw [b _ p,b _ q] at eq
    exact n x z (sub _ p) (sub _ q) eq
  refine ⟨S,fun x p => V.laws.omegaTwo_spec.1.1.1 _ i _ (sub x p),ZFCModel.trans bound (below_one j),?_⟩
  intro x p
  obtain ⟨z,r,rfl⟩ := (e.members _ _).mp (h _ p)
  have z₀ := y _ p
  rw [l _ p] at z₀
  have eq := map_at (lift_map e v) ((e.graph _ _ _).mpr (v.2 _ r).2)
  rw [eq] at z₀
  exact (e.mem _ _).mpr ((s _).mpr ⟨r,_,(e.mem _ _).mp z₀,(v.2 _ r).2⟩)

end IU13B2.Dyadic.InternalTree.Loom
