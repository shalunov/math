import Ground1631
import Arrays1631

/-! Boolean truth on the original fixed domains. All graphs are W-names.
We read the fibres on the stated domains. Extra pairs off a domain are
irrelevant. A tuple is a family of arbitrary names, with its graph
used as the actual argument of a decoder. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace IU1631
open Cardinal EastonBV EastonBV.Name IU1632
universe u v
variable {B I : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

def checked (B : Type u) [CompleteBooleanAlgebra B] (c : Color κ) : Name B :=
  check (ordLabel κ.ord c)

def atTuple (D : Name B) (t : I → Name B) (y : Name B) : B :=
  mem (pair (graph t) y) D

def tupleType (κ : Cardinal.{u}) (t : I → Name B) : B :=
  ⨅ i, mem (t i) (check (ordPreset κ.ord))

/-- Both existence and functionality apply to all tuples of ordinal names,
including tuples that nowhere coincide with a ground tuple. -/
def decoderTruth (I : Type u) (κ : Cardinal.{u}) (D : Name B) : B :=
  ⨅ t : I → Name B, tupleType κ t ⇨
    ((⨆ y, mem y (check (ordPreset κ.ord)) ⊓ atTuple D t y) ⊓
     (⨅ y, ⨅ z, (atTuple D t y ⊓ atTuple D t z) ⇨ beq y z))

theorem decoder_unique {p : B} {D : Name B} {t : I → Name B} {y z : Name B}
    (h : p ≤ decoderTruth I κ D) (ht : p ≤ tupleType κ t)
    (hy : p ≤ atTuple D t y) (hz : p ≤ atTuple D t z) : p ≤ beq y z := by
  have hx := (le_inf le_rfl ht).trans (le_himp_iff.mp (h.trans (iInf_le _ t)))
  have hu := ((hx.trans inf_le_right).trans (iInf_le _ y)).trans (iInf_le _ z)
  exact (le_inf le_rfl (le_inf hy hz)).trans (le_himp_iff.mp hu)

theorem transport {p : B} {D E : Name B} {t s : I → Name B} {y z : Name B}
    (hd : p ≤ beq D E) (ht : ∀ i, p ≤ beq (t i) (s i)) (hy : p ≤ beq y z)
    (h : p ≤ atTuple D t y) : p ≤ atTuple E s z := by
  have hg : p ≤ beq (graph t) (graph s) := by rw [graph_eq]; exact le_iInf ht
  have hm := (le_inf (pair_congr hg hy) h).trans (mem_congr_item _ _ D)
  have hs : p ≤ sub D E := hd.trans (by rw [beq_iff]; exact inf_le_left)
  exact (le_inf le_rfl hm).trans (mem_congr_set hs)

/-- Picking one positive piece of an existential does not decide the witness's entries. -/
theorem positivePiece {J : Type v} {p : B} (hp : ⊥ < p) {f : J → B}
    (h : p ≤ ⨆ j, f j) : ∃ j, ⊥ < p ⊓ f j := by
  by_contra hn
  apply hp.not_ge
  have e : p ⊓ (⨆ j, f j) ≤ ⊥ := by
    rw [inf_iSup_eq]
    refine iSup_le fun j => ?_
    by_contra hne
    exact hn ⟨j, lt_of_le_not_ge bot_le hne⟩
  exact (le_inf le_rfl h).trans e

namespace System
variable (S : System.{u})

/-- The ground keys flatten an ordinal-indexed family of systems.
Each decoder gets its own tuple domain. -/
def listType (κ : Cardinal.{u}) (τ : Ordinal.{u}) (L : Name B) : B :=
  Raw.reads (τ.ToType × S.decoder) L ⊓
  ⨅ j : τ.ToType, ⨅ d : S.decoder, decoderTruth (S.slot d) κ (Raw.read L (j,d))

/-- A single name F gives one colour for each shared label and ground input. -/
def witness (κ : Cardinal.{u}) {τ : Ordinal.{u}} (L A : Name B)
    (j : τ.ToType) (F : Name B) : B :=
  typed S.Key κ F ⊓ ⨅ x : S.Entry,
    atTuple (Raw.read L (j, x.1)) (fun i => Raw.read F (S.key x i)) (Raw.read A x)

/-- The index and the entire shared labelling family are chosen outside
the meet over all entries. The target ranges over every name. -/
def coversTruth (κ : Cardinal.{u}) (τ : Ordinal.{u}) (L : Name B) : B :=
  S.listType κ τ L ⊓
    ⨅ A : Name B, typed S.Entry κ A ⇨ ⨆ j : τ.ToType, ⨆ F : Name B, S.witness κ L A j F

def listTruth (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u})
    (τ : Ordinal.{u}) : B :=
  ⨆ L : Name B, S.coversTruth κ τ L

def extensionNumber (κ : Cardinal.{u}) (p : B) : WithTop Cardinal.{u} :=
  number (fun τ => p ≤ S.listTruth B κ τ)

end System
end IU1631
