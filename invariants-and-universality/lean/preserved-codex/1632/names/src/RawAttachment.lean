import RawData
import RawEnumeration
import RawRoster

/-! Pull back the raw relations and function graphs along mixed indices
of the repeated enumeration. No extra extensionality data is supplied. -/
noncomputable section
namespace IU1632.Raw
open EastonBV EastonBV.Name FirstOrder FirstOrder.Language Cardinal
universe u
variable {B K : Type u} [CompleteBooleanAlgebra B] {L : Language.{u,u}} {p c : B}

/-- One name below p is a ground-language structure with a nonempty
domain of size at most the checked κ. -/
def hostValue (L : Language.{u,u}) (κ : Cardinal.{u}) (s : Name B) : B :=
  reads (Keys L) s ⊓ (decode L s).lawful ⊓ smallValue (decode L s).A κ

structure Attachment (S : Components L B) (p : B) (K : Type u) where
  valid : p ≤ S.lawful
  D : Roster S.A p K

theorem attach {s : Name B} {κ : Cardinal.{u}} (hp : ⊥ < p)
    (hs : p ≤ hostValue L κ s) :
    Nonempty (Attachment (decode L s) p κ.ord.ToType) := by
  obtain ⟨e, hi, hc⟩ := enumerate hp (hs.trans inf_le_right)
  exact ⟨⟨hs.trans (inf_le_left.trans inf_le_right), Roster.extend e hi hc⟩⟩

namespace Attachment
variable {S : Components L B} (T : Attachment S p K)

def point (i : K) : Index B K := by
  classical
  refine ⟨fun j => if j = i then ⊤ else ⊥, top_unique (le_iSup_of_le i ?_), ?_⟩
  · simp
  · intro j k hjk
    by_cases h : j = i
    · subst j
      simp [hjk.symm]
    · simp [h]

variable [Nonempty K]

/-- The graphs use actual W-name membership and ordered pairs. -/
def tables : GraphName L p where
  X := K
  E x y := beq (T.D.realize x) (T.D.realize y)
  R r x := S.rel r (T.D.realize ∘ x)
  G f x y := S.graph f (T.D.realize ∘ x) (T.D.realize y)
  indexEq x y := inf_le_left.trans (T.D.agree x y)
  sym _ _ := inf_le_left.trans_eq (beq_symm _ _)
  tr _ _ _ _ _ h k := chain h k
  relEq r x y _ _ h hx :=
    substitute (tuple_congr (T.D.realize ∘ x) (T.D.realize ∘ y) h) hx
  graphEq f _ _ _ _ _ _ h hz hx := S.graph_congr f h hz hx
  total := by
    intro n f x
    have h := S.output_spec T.valid f (T.D.realize ∘ x) (fun i => T.D.member _)
    obtain ⟨y,hy⟩ := T.D.represent le_rfl _ (h.trans inf_le_left)
    exact le_iSup_of_le y (S.graph_congr f (x := T.D.realize ∘ x) (fun _ => same) hy
      (h.trans inf_le_right))
  functional := by
    intro n f x y z b hb hy hz
    exact S.unique (hb.trans T.valid) f (T.D.realize ∘ x)
      (fun _ => hb.trans (T.D.member _))
      (le_inf (hb.trans (T.D.member y)) hy) (le_inf (hb.trans (T.D.member z)) hz)

theorem tables_small : T.tables.small K := by
  apply le_iSup_of_le (point (B := B))
  apply le_iInf
  intro x
  have eq (i : K) : (⊤ : B) ≤ beq (T.D.realize (point i)) (T.D.e i) := by
    have h := T.D.realize_at (point i) i
    simpa only [point, ↓reduceIte] using h
  exact ((le_inf le_rfl (T.D.member x)).trans (T.D.cover _)).trans
    (iSup_mono fun i => chain (le_top.trans (eq i)) (flip le_rfl))

def presentation : Host L p :=
  letI : Nonempty (Index B T.tables.X) := ⟨point (B := B) (Classical.arbitrary K)⟩
  T.tables.host

theorem small : T.presentation.small K :=
  letI : Nonempty (Index B T.tables.X) := ⟨point (B := B) (Classical.arbitrary K)⟩
  T.tables.host_small T.tables_small

theorem output_graph {n} (f : L.Functions n) (x : Fin n → Index B K) :
    p ≤ S.graph f (T.D.realize ∘ x) (T.D.realize (T.presentation.op f x)) :=
  letI : Nonempty (Index B T.tables.X) := ⟨point (B := B) (Classical.arbitrary K)⟩
  (T.tables.chooseValue f x).choose_spec

theorem term_match {α : Type*} {x : α → Name B} {v : α → Index B K} (hc : c ≤ p)
    (h : ∀ i, c ≤ beq (x i) (T.D.realize (v i))) (t : L.Term α) :
    c ≤ beq (S.term x t) (T.D.realize (T.presentation.term v t)) := by
  induction t with
  | var i => exact h i
  | func f t ih =>
    let y := fun i => S.term x (t i)
    let w : Fin _ → Index B K := fun i => T.presentation.term v (t i)
    have hy (i) : c ≤ mem (y i) S.A :=
      substitute (flip (ih i)) (hc.trans (T.D.member _))
    have h₁ := S.output_spec (hc.trans T.valid) f y hy
    have h₂ := hc.trans (T.output_graph f w)
    exact S.unique (hc.trans T.valid) f y hy h₁
      (le_inf (hc.trans (T.D.member _))
        (S.graph_congr f (fun i => flip (ih i)) same h₂))

end Attachment
end IU1632.Raw

#print axioms IU1632.Raw.attach
#print axioms IU1632.Raw.Attachment.small
#print axioms IU1632.Raw.Attachment.term_match
