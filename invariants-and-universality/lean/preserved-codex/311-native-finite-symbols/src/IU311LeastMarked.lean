import IU311BoardLaw

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment
open InvariantsUniversality.RowCore InvariantsUniversality.RowPermutation
open IU311FiniteSymbols IU311MarkedBank IU311OrdinalReadout IU311Omit
open IU311CategoryDock IU311SameBankWitness IU311CrossBank IU311BoardLaw IU311OverlapLayout
open scoped Classical IU311FiniteSymbols Topology

namespace IU311LeastMarked

structure Witness {K : Type} (m : K → ℕ) (H : ∀ k, ListObservation (m k))
    {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U) (w : Cantor) where
  k : K
  s : Fin (m k) ↪ Xh
  p : Pattern (m k)
  shape_exact : p.val = shape s
  board : ActualBoard B s p
  F : Finset ℕ
  seen : w ∈ sectionList (residual ValueList) (chartValue H ⟨k,p⟩) F (eraseMarker board.z)

variable {K : Type} {m : K → ℕ} {H : ∀ k, ListObservation (m k)}
  {U : ℕ → Set ValueList} {B : ActualThreeColumnBank U} {w : Cantor}

noncomputable def Witness.marks (v : Witness m H B w) : Finset Cantor :=
  v.F.image (eraseMarker v.board.z)

def Witness.read (v : Witness m H B w) : Rows (v.F : Set ℕ) := fun i =>
  eraseMarker v.board.z i.val

theorem Witness.read_injective (v : Witness m H B w) : Injective v.read := by
  intro i j h
  exact Subtype.ext (v.board.tail_injective h)

theorem Witness.read_range (v : Witness m H B w) : range v.read = (v.marks : Set Cantor) := by
  ext x
  change (∃ i : (v.F : Set ℕ), eraseMarker v.board.z i.val = x) ↔
    x ∈ v.F.image (eraseMarker v.board.z)
  rw [Finset.mem_image]
  exact ⟨fun ⟨i,e⟩ => ⟨i.val,i.property,e⟩,fun ⟨i,hi,e⟩ => ⟨⟨i,hi⟩,e⟩⟩

theorem Witness.actual_emits (v : Witness m H B w) (bank : GoodBank m H B) :
    w ∈ ((H v.k).value (v.s.trans (embedding (remaining B 0)))).val := by
  have contain := (bank.array v.board.z v.board.good).2
  have hw := contain v.k v.p v.F v.seen
  have actual : chartValue H ⟨v.k,v.p⟩ (eraseMarker v.board.z) =
      ((H v.k).value (v.s.trans (embedding (remaining B 0)))).val :=
    flatAnswers_actual _ _ _ (actual_presents B 0 v.s v.p v.shape_exact _ v.board.r)
  exact actual ▸ hw

theorem witness_exists (bank : GoodBank m H B) (k : K) (hn : 0 < m k)
    (s : Fin (m k) ↪ Xh) (hw : w ∈ ((H k).value (s.trans (embedding (remaining B 0)))).val) :
    ∃ v : Witness m H B w, v.k = k ∧ HEq v.s s := by
  let p : Pattern (m k) := ⟨shape s,pattern_realized s hn⟩
  obtain ⟨v⟩ := actualBoard_exists B s p rfl
  have read : chartValue H ⟨k,p⟩ (eraseMarker v.z) =
      ((H k).value (s.trans (embedding (remaining B 0)))).val :=
    flatAnswers_actual _ _ _ (actual_presents B 0 s p rfl _ v.r)
  have hRead : w ∈ chartValue H ⟨k,p⟩ (eraseMarker v.z) := by rw [read]; exact hw
  obtain ⟨F,hF⟩ := (bank.array v.z v.good).1 k p w hRead
  exact ⟨⟨k,s,p,rfl,v,F,hF⟩,rfl,HEq.rfl⟩

/-- Trim to the actual shared reals, on the original left copy and
left chart, with no choice of a replacement occurrence. -/
theorem trim_witness (bank : GoodBank m H B) (v u : Witness m H B w) :
    ∃ q : Witness m H B w, (q.marks : Set Cantor) = (v.marks : Set Cantor) ∩ (u.marks : Set Cantor) ∧
      q.k = v.k ∧ HEq q.s v.s ∧ HEq q.p v.p ∧ HEq q.board v.board := by
  let x := v.read
  let y := u.read
  have trim := actual_pair_overlap_for_banked_marks x y H ⟨v.k,v.p⟩ ⟨u.k,u.p⟩ B bank.cross
    v.read_injective u.read_injective (fun j => v.board.tail_banked j) (fun j => u.board.tail_banked j)
  have lv : w ∈ literal v.F (chartValue H ⟨v.k,v.p⟩) (residual (Rows ((v.F : Set ℕ)ᶜ))) x := by
    change w ∈ literal v.F (chartValue H ⟨v.k,v.p⟩) (residual (Rows ((v.F : Set ℕ)ᶜ)))
      ((v.F : Set ℕ).domRestrict (eraseMarker v.board.z))
    rw [← cat_literal]
    exact v.seen
  have lu : w ∈ literal u.F (chartValue H ⟨u.k,u.p⟩) (residual (Rows ((u.F : Set ℕ)ᶜ))) y := by
    change w ∈ literal u.F (chartValue H ⟨u.k,u.p⟩) (residual (Rows ((u.F : Set ℕ)ᶜ)))
      ((u.F : Set ℕ).domRestrict (eraseMarker u.board.z))
    rw [← cat_literal]
    exact u.seen
  let NF := small (LMark x y)
  have area : w ∈ sectionList (residual ValueList) (chartValue H ⟨v.k,v.p⟩) NF (eraseMarker v.board.z) := by
    rw [cat_literal]
    exact (trim ⟨lv,lu⟩).1
  let q : Witness m H B w := {v with F := NF, seen := area}
  refine ⟨q,?_,rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩
  rw [← Witness.read_range q,← Witness.read_range v,← Witness.read_range u]
  exact actual_overlap x y

def Least (v : Witness m H B w) : Prop :=
  ∀ u : Witness m H B w, v.marks ⊆ u.marks

/-- Literal generic marked windows have a single least finite set of
actual raw reals across all arities, charts, and emitted lists. -/
theorem least_raw_marking (bank : GoodBank m H B) (h : Nonempty (Witness m H B w)) :
    ∃ v : Witness m H B w, Least v := by
  have existsCard : ∃ i : ℕ, ∃ v : Witness m H B w, v.marks.card = i := by
    obtain ⟨u⟩ := h
    exact ⟨u.marks.card,u,rfl⟩
  obtain ⟨v,card⟩ := Nat.find_spec existsCard
  refine ⟨v,fun u => ?_⟩
  obtain ⟨q,marks,_,_,_,_⟩ := trim_witness bank v u
  have l : q.marks ⊆ v.marks := by
    intro r hr
    exact ((Set.ext_iff.mp marks r).mp hr).1
  have rv : q.marks ⊆ u.marks := by
    intro r hr
    exact ((Set.ext_iff.mp marks r).mp hr).2
  have min : v.marks.card ≤ q.marks.card :=
    card ▸ Nat.find_min' existsCard ⟨q,rfl⟩
  rw [← Finset.eq_of_subset_of_card_le l min]
  exact rv

/-- On every occurrence the global smallest marking itself is a witness,
not merely contained in a larger marked window. -/
theorem least_works_at_every_occurrence (bank : GoodBank m H B)
    {v : Witness m H B w} (least : Least v) (u : Witness m H B w) :
    ∃ q : Witness m H B w, q.marks = v.marks ∧ q.k = u.k ∧ HEq q.s u.s ∧
      HEq q.p u.p ∧ HEq q.board u.board := by
  obtain ⟨q,eq,hk,hs,hp,hb⟩ := trim_witness bank u v
  have h : (q.marks : Set Cantor) = (v.marks : Set Cantor) := by
    rw [eq,inter_eq_right.mpr]
    exact least u
  exact ⟨q,Finset.coe_injective h,hk,hs,hp,hb⟩

end IU311LeastMarked

#print axioms IU311LeastMarked.witness_exists
#print axioms IU311LeastMarked.trim_witness
#print axioms IU311LeastMarked.least_raw_marking
#print axioms IU311LeastMarked.least_works_at_every_occurrence
