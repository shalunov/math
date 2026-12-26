import IU17141.Common
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Hall's condition for the endpoint-slot matching of lines 102–109.
No finiteness assumption on the whole graph or its edge set is made. -/
namespace PlanarHost

open SimpleGraph Finset
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {a Δ : ℕ}

theorem Bounded.induce (hb : Bounded G Δ) (S : Set V) : Bounded (G.induce S) Δ := by
  intro x
  obtain ⟨s, hs, hd⟩ := hb x
  refine ⟨s.subtype (· ∈ S), fun y => ?_, ?_⟩
  · rw [mem_subtype, hs]
    rfl
  · rw [card_subtype]
    exact (card_filter_le _ _).trans hd

/-- The support of a finite set of edges. -/
noncomputable def ends (F : Finset G.edgeSet) : Finset V := F.biUnion (fun e => e.val.toFinset)

def Sparse (G : SimpleGraph V) (a : ℕ) : Prop :=
  ∀ F : Finset G.edgeSet, F.card ≤ (ends F).card * a

theorem subcubic (hb : Bounded G Δ) (hΔ : Δ ≤ 3) : Sparse G 2 := by
  intro F
  let X := ends F
  have inc (x : V) : (F.filter (fun e => x ∈ e.val)).card ≤ Δ := by
    obtain ⟨s, hs, hd⟩ := hb x
    have hit : (F.filter (fun e => x ∈ e.val)).image Subtype.val ⊆ s.image (fun y => s(x,y)) := by
      intro e he
      obtain ⟨e, hh, rfl⟩ := mem_image.mp he
      have h := (mem_filter.mp hh).2
      have hxy : G.Adj x (Sym2.Mem.other h) := by
        rw [← G.mem_edgeSet, Sym2.other_spec h]
        exact e.property
      exact mem_image.mpr ⟨_, (hs _).mpr hxy, Sym2.other_spec h⟩
    rw [← card_image_of_injective _ Subtype.val_injective]
    exact (card_le_card hit).trans (card_image_le.trans hd)
  have double : F.card * 2 ≤ X.card * Δ := by
    calc
      _ = ∑ e ∈ F, (X.filter (fun x => x ∈ e.val)).card := by
        rw [← Nat.nsmul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro e he
        have h : X.filter (fun x => x ∈ e.val) = e.val.toFinset := by
          ext x
          rw [mem_filter, Sym2.mem_toFinset]
          exact and_iff_right_of_imp fun hx => mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hx⟩
        rw [h, Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.property)]
      _ = ∑ x ∈ X, (F.filter (fun e => x ∈ e.val)).card := by
        simp only [card_filter]
        rw [sum_comm]
      _ ≤ ∑ _x ∈ X, Δ := sum_le_sum fun x _ => inc x
      _ = _ := by simp
  have := double.trans (Nat.mul_le_mul_left X.card hΔ)
  change F.card ≤ X.card * 2
  omega

/-- Match edges to slots over either endpoint using Mathlib's infinite Hall theorem. -/
theorem orient (hb : Bounded G Δ) (hs : Sparse G a) : Oriented G a := by
  let slots : G.edgeSet → Finset (V × Fin a) := fun e => e.val.toFinset ×ˢ univ
  have hall (F : Finset G.edgeSet) : F.card ≤ (F.biUnion slots).card := by
    have he : F.biUnion slots = ends F ×ˢ (univ : Finset (Fin a)) := by
      ext p
      simp [slots, ends]
    rw [he, card_product, card_univ, Fintype.card_fin]
    exact hs F
  obtain ⟨pick, hinj, hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective slots).mp hall
  choose nb hn _ using hb
  let tail : V → V → Prop := fun x y => ∃ h : s(x,y) ∈ G.edgeSet, (pick ⟨s(x,y), h⟩).1 = x
  let out (x : V) := (nb x).filter (tail x)
  have readback (x y : V) : y ∈ out x ↔ tail x y := by
    unfold out
    rw [mem_filter, hn]
    exact and_iff_right_of_imp fun ⟨h,_⟩ => (G.mem_edgeSet).mp h
  refine ⟨out, ?_, ?_⟩
  · intro x
    let slot : (out x) → Fin a := fun y =>
      (pick ⟨s(x,y.val), ((readback _ _).mp y.property).choose⟩).2
    have inj : Function.Injective slot := by
      intro y z he
      have eq := hinj (Prod.ext
        (((readback _ _).mp y.property).choose_spec.trans
          ((readback _ _).mp z.property).choose_spec.symm) he)
      apply Subtype.ext
      rcases Sym2.eq_iff.mp (congrArg Subtype.val eq) with h | h
      · exact h.2
      · exact h.2.trans h.1
    simpa using Fintype.card_le_of_injective slot inj
  · intro x y
    rw [readback, readback]
    constructor
    · intro h
      let e : G.edgeSet := ⟨s(x,y), G.mem_edgeSet.mpr h⟩
      have hp : (pick e).1 ∈ s(x,y) := Sym2.mem_toFinset.mp (mem_product.mp (hmem e)).1
      rcases Sym2.mem_iff.mp hp with h' | h'
      · exact .inl ⟨e.property, h'⟩
      · right
        refine ⟨G.mem_edgeSet.mpr h.symm, ?_⟩
        have he : (⟨s(y,x), G.mem_edgeSet.mpr h.symm⟩ : G.edgeSet) = e :=
          Subtype.ext Sym2.eq_swap
        rw [he]
        exact h'
    · rintro (⟨h,_⟩ | ⟨h,_⟩)
      · exact G.mem_edgeSet.mp h
      · exact (G.mem_edgeSet.mp h).symm

end PlanarHost
