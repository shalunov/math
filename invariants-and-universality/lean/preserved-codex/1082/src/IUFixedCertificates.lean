import IUActualGround

/-!
## Collecting certificates in a transitive ground

Separate the indices for which some valid certificate has an entry.
Collection supplies a set containing a witness at each such index.
After a second Separation discards any other, invalid members, Union
produces a single certificate with the same coverage.  All parameters
of the three sentences are ordinary variables of the membership language.
-/

set_option autoImplicit false

namespace IU1082.Conventional

open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

namespace Cert

def Valid (M C O w R X : ZFSet.{0}) : Prop :=
  ∀ i ∈ w, ∀ p ∈ C, ∀ t ∈ M, pair (pair i p) t ∈ X →
    (∀ e ∈ t, ∃ j ∈ w, ∃ r ∈ C, ∃ s ∈ C, ∃ v ∈ M,
      e = pair v r ∧ pair r p ∈ O ∧ pair (pair j i) r ∈ R ∧
      pair r s ∈ O ∧ pair (pair j s) v ∈ X) ∧
    (∀ j ∈ w, ∀ q ∈ C, pair q p ∈ O → pair (pair j i) q ∈ R →
      ∃ r ∈ C, ∃ s ∈ C, ∃ v ∈ M, pair r q ∈ O ∧ pair r s ∈ O ∧
      pair (pair j s) v ∈ X ∧ pair v r ∈ t)

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:25 " ⟹ₘ " => implies

def validTest (c o w R X : Tm) : Fm :=
  Ab w fun i => Ab c fun p => A fun t => pack (pack i p) t ∊ₘ X ⟹ₘ
    (Ab t fun e => Eb w fun j => Eb c fun r => Eb c fun s => E fun v =>
      e ≐ₘ pack v r ∧ₘ pack r p ∊ₘ o ∧ₘ pack (pack j i) r ∊ₘ R ∧ₘ
      pack r s ∊ₘ o ∧ₘ pack (pack j s) v ∊ₘ X) ∧ₘ
    (Ab w fun j => Ab c fun q => pack q p ∊ₘ o ⟹ₘ pack (pack j i) q ∊ₘ R ⟹ₘ
      Eb c fun r => Eb c fun s => E fun v =>
        pack r q ∊ₘ o ∧ₘ pack r s ∊ₘ o ∧ₘ pack (pack j s) v ∊ₘ X ∧ₘ pack v r ∊ₘ t)

def atIndex (c o w R z X : Tm) : Fm :=
  validTest c o w R X ∧ₘ E fun t => pack z t ∊ₘ X

def indexSeparation : Formula :=
  (A fun c => A fun o => A fun w => A fun R => A fun d =>
    separate d fun z => E fun X => atIndex c o w R z X) 0

def collectFor (ψ : Tm → Tm → Fm) : Fm :=
  A fun a => (Ab a fun x => E fun y => ψ x y) ⟹ₘ
    E fun b => Ab a fun x => Eb b fun y => ψ x y

def witnessCollection : Formula :=
  (A fun c => A fun o => A fun w => A fun R => collectFor (atIndex c o w R)) 0

def validSeparation : Formula :=
  (A fun c => A fun o => A fun w => A fun R => A fun d =>
    separate d (validTest c o w R)) 0

private def AtIndex (M C O w R z X : ZFSet.{0}) : Prop :=
  Valid M C O w R X ∧ ∃ t ∈ M, pair z t ∈ X

private def Collection (M : ZFSet.{0}) (ψ : ZFSet.{0} → ZFSet.{0} → Prop) : Prop :=
  ∀ a ∈ M, (∀ x ∈ a, ∃ y ∈ M, ψ x y) → ∃ b ∈ M, ∀ x ∈ a, ∃ y ∈ b, ψ x y

/-- Both clauses use only positive membership tests for the further
entries.  Each entry of a union can therefore use its original witnesses. -/
theorem valid_sUnion {M C O w R S : ZFSet.{0}} (h : ∀ X ∈ S, Valid M C O w R X) :
    Valid M C O w R (sUnion S) := by
  intro i hi p hp t ht he
  obtain ⟨X, hX, hx⟩ := mem_sUnion.mp he
  obtain ⟨left, right⟩ := h X hX i hi p hp t ht hx
  constructor
  · intro e het
    obtain ⟨j, hj, r, hr, s, hs, v, hv, h₁, h₂, h₃, h₄, h₅⟩ := left e het
    exact ⟨j, hj, r, hr, s, hs, v, hv, h₁, h₂, h₃, h₄, mem_sUnion.mpr ⟨X, hX, h₅⟩⟩
  · intro j hj q hq hqp hji
    obtain ⟨r, hr, s, hs, v, hv, h₁, h₂, h₃, h₄⟩ := right j hj q hq hqp hji
    exact ⟨r, hr, s, hs, v, hv, h₁, h₂, mem_sUnion.mpr ⟨X, hX, h₃⟩, h₄⟩

end Cert

open Cert

def certificateSentences : List Formula := [indexSeparation, witnessCollection, validSeparation]

theorem certificateClosed (s : Formula) (hs : s ∈ certificateSentences) : s.Scoped 0 := by
  simp only [certificateSentences, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> decide

theorem certificates_of_sentences {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ certificateSentences, s.Realize M []) (hw : ZFSet.omega ∈ M)
    {R : ZFSet.{0}} (hr : R ∈ M) :
    ∃ U ∈ M, Valid M P.carrier P.orderCode ZFSet.omega R U ∧
      ∀ i ∈ ZFSet.omega, ∀ p ∈ P.carrier, ∀ X ∈ M,
        Valid M P.carrier P.orderCode ZFSet.omega R X →
        (∃ t ∈ M, pair (pair i p) t ∈ X) → ∃ t ∈ M, pair (pair i p) t ∈ U := by
  have ev (s : Formula) (hs : s ∈ certificateSentences) : s.eval M [] :=
    (realize_iff P (hM.base P) s (certificateClosed s hs)).mp (h s hs)
  have indices : ∀ C ∈ M, ∀ O ∈ M, ∀ w ∈ M, ∀ R ∈ M, ∀ d ∈ M,
      DecisionFormula.Separate M d (fun z => ∃ X ∈ M, AtIndex M C O w R z X) :=
    ev indexSeparation (by simp [certificateSentences])
  have collect : ∀ C ∈ M, ∀ O ∈ M, ∀ w ∈ M, ∀ R ∈ M,
      Collection M (AtIndex M C O w R) :=
    ev witnessCollection (by simp [certificateSentences])
  have filterValid : ∀ C ∈ M, ∀ O ∈ M, ∀ w ∈ M, ∀ R ∈ M, ∀ d ∈ M,
      DecisionFormula.Separate M d (Valid M C O w R) :=
    ev validSeparation (by simp [certificateSentences])
  have B := groundBase P (hM.base P)
  obtain ⟨A, hA, ia⟩ := indices _ P.carrier_mem _ P.order_mem _ hw _ hr _ (B.prod hw P.carrier_mem)
  obtain ⟨D, hD, cd⟩ := collect _ P.carrier_mem _ P.order_mem _ hw _ hr _ hA
    (fun z hz => ((ia z (P.down hA hz)).mp hz).2)
  obtain ⟨S, hS, fs⟩ := filterValid _ P.carrier_mem _ P.order_mem _ hw _ hr _ hD
  refine ⟨sUnion S, B.sUnion hS, valid_sUnion (fun X hx => ((fs X (P.down hS hx)).mp hx).2), ?_⟩
  intro i hi p hp X hX valid entry
  have hm := B.pair (P.down hw hi) (P.down P.carrier_mem hp)
  have hz := (ia _ hm).mpr ⟨pair_mem_prod.mpr ⟨hi, hp⟩, X, hX, valid, entry⟩
  obtain ⟨Y, hy, hv, t, ht, he⟩ := cd _ hz
  have hyS := (fs Y (P.down hD hy)).mpr ⟨hy, hv⟩
  exact ⟨t, ht, mem_sUnion.mpr ⟨Y, hyS, he⟩⟩

end IU1082.Conventional
