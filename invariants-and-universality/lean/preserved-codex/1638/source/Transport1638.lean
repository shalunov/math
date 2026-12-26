import API1638

/-! The price of a family is unchanged by an order isomorphism of the
forcing algebras. The same list index and the same ground tuple are
tested after transport, with every name shifted by one common map. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1638
open Cardinal IU1632 IU.Root.Packing
universe u
variable {B D X J : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra D]
    {r : ℕ} {a b τ : Cardinal.{u}} {p : B}

/-- Transport every cell of a partition along a complete order isomorphism. -/
def shift (e : B ≃o D) (x : Index B X) : Index D X where
  piece i := e (x.piece i)
  total := by rw [← e.map_iSup, x.total, e.map_top]
  apart := by
    intro i j hij
    apply disjoint_iff.mpr
    rw [← e.map_inf, disjoint_iff.mp (x.apart hij), e.map_bot]

theorem shift_piece (e : B ≃o D) (x : Index B X) (i : X) :
    (shift e x).piece i = e (x.piece i) := rfl

theorem shift_inverse (e : B ≃o D) (x : Index D X) :
    shift e (shift e.symm x) = x :=
  IU1631.partition_ext (fun _ => e.apply_symm_apply _)

theorem reads_iso (e : B ≃o D) {H : Named B r b X} {A : Named B r a X}
    {f : Labels B r a b} (h : Reads p H A f) :
    Reads (e p) (fun t => shift e (H t)) (fun x => shift e (A x))
      (fun i y => shift e (f i y)) := by
  intro x t z q hq hf ha
  exact e.symm_apply_le.mp (h x t z (e.symm q) (e.symm_apply_le.mpr hq)
    (fun i => e.symm_apply_le.mpr (hf i)) (e.symm_apply_le.mpr ha))

theorem covers_iso (e : B ≃o D) {H : J → Named B r b X} (h : Covers a p H) :
    Covers a (e p) (fun j t => shift e (H j t)) := by
  intro A q hq hqp
  have hq' : ⊥ < e.symm q := (e.symm.map_bot.symm.trans_lt (e.symm.strictMono hq))
  obtain ⟨j, f, s, hs, hsq, hs'⟩ :=
    h (fun x => shift e.symm (A x)) (e.symm q) hq' (e.symm_apply_le.mpr hqp)
  refine ⟨j, fun i y => shift e (f i y), e s,
    e.map_bot.symm.trans_lt (e.strictMono hs), e.le_symm_apply.mp hsq, ?_⟩
  simpa only [shift_inverse] using reads_iso e hs'

theorem budget_shift (e : B ≃o D) (h : Budget p r a b X τ) :
    Budget (e p) r a b X τ := by
  obtain ⟨J, hJ, H, hc⟩ := h
  exact ⟨J, hJ, _, covers_iso e hc⟩

theorem budget_iso (e : B ≃o D) (p : B) (r : ℕ) (a b : Cardinal.{u}) (X : Type u)
    (τ : Cardinal.{u}) : Budget (e p) r a b X τ ↔ Budget p r a b X τ := by
  refine ⟨fun h => ?_, budget_shift e⟩
  simpa only [e.symm_apply_apply] using budget_shift e.symm h

end IU1638
end

#print axioms IU1638.shift
#print axioms IU1638.reads_iso
#print axioms IU1638.covers_iso
#print axioms IU1638.budget_iso
