import MixedSupport

/-! # Origin of signed source decisions

A decision does not require a new guest after passage to a larger product.
Its truth can be pulled from the actual earlier order of the signed stage.
The unconditional producer at the end of this file is scoped to the two
signed guests proved in the frozen source.
-/

set_option autoImplicit false
set_option warningAsError true

universe u
namespace MixedSupport
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual LockedRows
variable {P S X : Type u} [Preorder P] [Preorder S] {ν : Cardinal.{u}}

/-- Exact projection, with no replacement of the public stage carrier. -/
def previous (hν : ν.IsRegular) (one : X → PosetRO P) (two : X → X → PosetRO P) :
    Projection (SignedStage P X ν one two) P where
  read p := p.earlier
  mono := SignedStage.prefix_mono
  lift := fun p q h => by
    obtain ⟨r,hr,hr',_⟩ := SignedStage.prefix_complete p q h
    exact ⟨r,hr,hr'⟩
  onto := fun q => by
    have h : #(∅ : Set X) < ν := (Cardinal.mk_eq_zero_iff.2 ⟨fun x => x.property⟩).trans_lt hν.pos
    exact ⟨⟨q,∅,h,by simp,by simp⟩,rfl⟩

/-- Compatibility with the actual preparation pull used in stageOneTest. -/
theorem prefix_prep_agrees {Rows : Type u} (C : PrefixHead Rows P ν)
    (π : Projection S P) (b : PosetRO (CoherentRows Rows ν)) :
    (C.pull π.read π.mono π.lift).prepPull b = π.pull (C.prepPull b) := by
  apply Heyting.Regular.coe_injective
  ext p
  change p ∈ roSet ((C.pull π.read π.mono π.lift).prepPull b) ↔ p ∈ roSet (π.pull (C.prepPull b))
  rw [← condition_le_iff,← condition_le_iff,π.read_condition,PrefixHead.prepPull_forces,PrefixHead.prepPull_forces]
  rfl

/-- An original binary decision on a checked pair is reflected and
preserved at every stage above it. -/
theorem original_decision (π : Projection S P)
    (Z : Name (PosetRO P)) (x y : PSet.{u}) (s : S) :
    (condition s ≤ mem (pair (check x) (check y)) (π.name Z) ∨
     condition s ≤ (mem (pair (check x) (check y)) (π.name Z))ᶜ) ↔
    (condition (π.read s) ≤ mem (pair (check x) (check y)) Z ∨
     condition (π.read s) ≤ (mem (pair (check x) (check y)) Z)ᶜ) := by
  rw [π.name_edge,← π.pull_compl,π.read_condition,π.read_condition]

variable {Rows : Type u}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

/-- Source decision on the unchanged first signed order, together with
all of its realizations above that prefix. No existential over a new
guest is substituted for the original independent source clause. -/
def OriginalDecision {H : N} (M : V → ActualStation H)
    (R : Name (PosetRO (Q × G))) (Z : Name (PosetRO (FirstSignedOrder M R)))
    (x y : V) (r : FirstSignedOrder M R) : Prop :=
  (condition r ≤ secondLiteralGuestBit Z x y ∨ condition r ≤ (secondLiteralGuestBit Z x y)ᶜ) ∧
  ∀ (U : Type u) [Preorder U] (π : Projection U (FirstSignedOrder M R)),
    (∃ s, π.read s = r) ∧ ∀ s, π.read s = r →
      (condition s ≤ mem (pair (check (L x)) (check (L y))) (π.name Z) ∨
       condition s ≤ (mem (pair (check (L x)) (check (L y))) (π.name Z))ᶜ)

theorem original_of_decided {H : N} (M : V → ActualStation H)
    (R : Name (PosetRO (Q × G))) (Z : Name (PosetRO (FirstSignedOrder M R)))
    (x y : V) (r : FirstSignedOrder M R)
    (h : condition r ≤ secondLiteralGuestBit Z x y ∨ condition r ≤ (secondLiteralGuestBit Z x y)ᶜ) :
    OriginalDecision M R Z x y r := by
  refine ⟨h,?_⟩
  intro U _ π
  refine ⟨π.onto r,?_⟩
  intro s hs
  rw [original_decision,hs]
  exact h

set_option maxHeartbeats 1600000 in
/-- A checked two-guest producer, including the original first-signed
condition witnessing the second guest's source pair at every legal cut.
The ambient projection may be taken at any cut of the outer product.
This does not construct a third or limit guest in the local iteration. -/
theorem actual_two_guests_in_product (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (hAt : (2 : Cardinal) ^ ν = succ ν) (owner : Rows) (base : V)
    (R : Name (PosetRO (Q × G))) (hSym : ∀ x y, firstLiteralGuestBit R x y = firstLiteralGuestBit R y x)
    (hRef : ∀ x, firstLiteralGuestBit R x x = ⊤) :
    ∃ H : N, ∃ M : V → ActualStation H, NamedTransitive H ∧
      (∃ (I : Type u) (params : I → N), ∀ i : V,
        ActualStationExtension H params owner i (fun j => M j.val) (M i)) ∧
      ∀ (later : Rows) (Z : Name (PosetRO (FirstSignedOrder M R))),
        ∃ H' : N, ∃ J : V → ActualStation H', NamedTransitive H' ∧
          (∃ (I : Type u) (params : I → N), ∀ i : V,
            ActualStationExtension H' params later i (fun j => J j.val) (J i)) ∧
          ∀ (U : Type u) [Preorder U] (π : Projection U (SecondSignedOrder M J R Z)) (p : U),
            ∃ q ≤ p, (π.read q).atoms = (π.read p).atoms ∧
              (∀ d : V, ∃ t : U,
                FirstLiteralCutAt M (π.read q).earlier (π.read t).earlier (π.read q).earlier.earlier.1 d ∧
                (π.read t).atoms = FirstLiteralStrictAtoms J (π.read q).earlier.earlier.1 (π.read q).atoms d) ∧
              ∀ x y z w : V, ExactAtom.image x z ∈ (π.read q).atoms →
                ExactAtom.image y w ∈ (π.read q).atoms →
                ∀ (e d : V) (a : Q), a ≤ (π.read q).earlier.earlier.1 →
                  condition a ≤ printedHeightTest J e d → x < d → y < d →
                    ∃ r, FirstLiteralCutAt M (π.read q).earlier r a d ∧ OriginalDecision M R Z x y r := by
  obtain ⟨H,M,hH,hM,hJ⟩ :=
    actual_second_literal_D_two_dense hν hων hGCH hAt owner base R hSym hRef
  refine ⟨H,M,hH,hM,?_⟩
  intro later Z
  obtain ⟨H',J,hH',hJ',h⟩ := hJ later Z
  refine ⟨H',J,hH',hJ',?_⟩
  intro U _ π p
  obtain ⟨s,hs,hA,hC,hD⟩ := h (π.read p)
  obtain ⟨q,hq,he⟩ := π.lift p s hs
  refine ⟨q,hq,?_⟩
  rw [he]
  refine ⟨hA,?_,?_⟩
  · intro d
    obtain ⟨t,ht⟩ := hC d
    obtain ⟨w,hw⟩ := π.onto t
    exact ⟨w,by rw [hw]; exact ht⟩
  · intro x y z w hx hy e d a ha hd hxd hyd
    obtain ⟨r,hr,hdec⟩ := hD x y z w hx hy e d a ha hd hxd hyd
    exact ⟨r,hr,original_of_decided M R Z x y r hdec⟩

end MixedSupport
