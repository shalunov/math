import RelayThreadPackage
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

theorem matched_universe (c : Collapse V H A U f forms) (m : V.mem B A)
    (t : V.isTrans B) (b : Count V B) :
    V.app f B = B ∧ ∀ x, V.mem x B → V.app f x = x := by
  have z := c.hull.elements _ m b
  suffices k : ∀ x, V.mem x B → V.app f x = x from
    ⟨c.fixed m b (fun _ l _ => k _ l),k⟩
  intro x j
  by_contra no
  obtain ⟨S,d⟩ := V.cut B (V.env f)
    (fun s => ∃ y, V.atPair (s 1) (s 0) y ∧ y ≠ s 0) (by int16410)
  obtain ⟨a,l,r⟩ := V.laws.foundation S (nonempty_set
    ((d _).mpr ⟨j,_,(c.maps.1.2 _ (z _ j)).2,no⟩))
  obtain ⟨i,_,g,y⟩ := (d _).mp l
  refine y ((map_at c.maps.1 g).symm.trans
    (c.fixed (z _ i) (ZFCModel.trans (sub_bound (t _ i)) b) ?_))
  intro v k h
  exact Classical.byContradiction fun u => r _ k
    ((d _).mpr ⟨t _ i _ k,_,(c.maps.1.2 _ h).2,u⟩)

theorem matched_table (c : Collapse V H A U f forms) (m : V.mem B A)
    (t : V.isTrans B) (b : Count V B) (s : V.mem S A)
    {J' : V.obj → V.obj → Prop} (r : V.Rel B B S J') : V.app f S = S := by
  obtain ⟨T,u⟩ := V.cartesian B B
  have v : V.sub S T := fun _ k => (u _).mpr (r.1 _ k)
  have z := (matched_universe c m t b).2
  apply c.fixed s (ZFCModel.trans (sub_bound v) (StemCode.count_product u b b))
  intro i j k
  obtain ⟨_,_,w,d,rfl⟩ := r.1 _ j
  rw [c.ordered k,z _ w,z _ d]

def oldSlots (V : ZFCModel.{0}) (P L A U f Y : V.obj) :=
  ∀ a p R, V.mem a A → V.mem p A → Cut V P (V.succ a) R →
    ∃ S, V.mem S Y ∧ V.Rel U U S (oldSlot V A f R L a p)

theorem prepared_packet [Countable V.obj] (c : Collapse V H A U f forms)
    (r : records V P L A U f f V.omega V.empty V.empty V.omegaTwo p K) :
    ∃ B S Y, Count V B ∧ V.sub S B ∧ V.sub Y B ∧ readyTables V P L A U f p K S ∧
      oldSlots V P L A U f Y := by
  obtain ⟨_,m⟩ := V.cartesian A A
  obtain ⟨S,a,t⟩ := count_tables c r
  obtain ⟨Y,b,y⟩ := count_slots c.hull.count m P L f U
  obtain ⟨_,z,q⟩ := count_union a b
  exact ⟨_,S,Y,z,fun _ i => (q _).mpr (.inl i),fun _ i => (q _).mpr (.inr i),t,y⟩

end IU13B2.Dyadic.InternalTree.Loom
