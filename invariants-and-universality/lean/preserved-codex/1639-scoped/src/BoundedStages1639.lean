import Counts1639

/-! §16.3.9. A bounded stage has a single named universal square.
Descent from a positive condition also supplies a ground host for each
ground class-two variety. The ground host is asserted to cover ground
guests only. The middle bound in Rows1639 uses the larger-cardinal
construction and makes no assertion that one such host accepts new guests. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal EastonBV EastonBV.Name IU1631 IU.Root IU.Root.Packing
open IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
namespace IU1639
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]

theorem ground_host_of_decoder (hk : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ)
    (ht : Result B κ) (p : B) (h : ⊥ < p) (L : Name B)
    (hl : p ≤ (square κ).coversTruth κ (1 : Cardinal.{u}).ord L)
    (E : Equations) (hw : GroupLaw.{u} E) :
    ∃ (H : Type u) (_ : Group H) (hs : #H ≤ κ),
      GroupModels E H ∧ ReceivesAll κ E H ∧
      ∀ (C : Type u) [CompleteBooleanAlgebra C] [Nontrivial C],
        lawsAt κ (asSet (fun n : NatKey.{u} => bit C (n.down ∈ encode E)))
          (asSet (bit C ∘ (guestCode (toOrdinalSlots hs)).1))
          (asSet (bit C ∘ (guestCode (toOrdinalSlots hs)).2)) = ⊤ := by
  have hA := (table_list hk _).mp ((ht.systems (square κ)).descend _ p h L hl)
  rw [card_ord] at hA
  obtain ⟨H,inst,hs,hm,hr⟩ := stage_host hk (single hk hp hA) E hw
  exact ⟨H,inst,hs,hm,hr,fun _ _ _ => (lawsAt_ground E _).mpr hm⟩

variable {S : Stage κ → Type u} [∀ i, CompleteBooleanAlgebra (S i)]
  [∀ i, Nontrivial (S i)]

/-- One choice per stage, fixed simultaneously before the identity set and
guest names. For every sufficiently large stage the codes are available
there and their joint satisfaction truth maps to its exact final value. -/
theorem bounded_decoders (hk : ℵ₀ ≤ κ) (h : HypothesisA κ)
    (hc : CCC B) (e : ∀ i, CompleteLatticeHom (S i) B)
    (hm : Monotone fun i => Set.range (e i))
    (hd : ∀ z : B, z ≠ ⊥ → ∃ i, ∃ w : S i, e i w ≠ ⊥ ∧ e i w ≤ z)
    (hsize : ∀ i, DensityLE (S i) κ) (hcc : ∀ i, CCC (S i)) :
    ∃ L : ∀ i, Name (S i),
      (∀ j, (square κ).coversTruth κ (1 : Cardinal.{u}).ord (L j) = ⊤) ∧
      (∀ j, #(ℕ → IU1632.Index (S j) (Slot κ)) = κ) ∧
      ∀ (p : B) (V D M : Name B), p ≤ sub V (check (roster NatKey.{u})) →
        p ≤ sub D (check (roster (Slot κ))) → p ≤ sub M (check (roster (Triple κ))) →
        ∃ i, ∀ j ≥ i, ∃ (r : NatKey.{u} → S j) (d : Slot κ → S j) (m : Triple κ → S j),
          p ≤ beq V (asSet (e j ∘ r)) ∧ p ≤ beq D (asSet (e j ∘ d)) ∧
          p ≤ beq M (asSet (e j ∘ m)) ∧
          e j (lawsAt κ (asSet r) (asSet d) (asSet m)) = lawsAt κ V D M := by
  have ht := fun i => stage_decoder hk h (hsize i) (hcc i)
  choose L hL using fun i => (ht i).2
  refine ⟨L,hL,fun j => ?_,bounded_names hk hc e hm hd⟩
  rw [mk_arrow,lift_uzero,mk_nat,lift_aleph0]
  exact (congrArg (fun c : Cardinal.{u} => c ^ ℵ₀) (ht j).1.count).trans h.1

end IU1639
