import Diagonal1645
import Tables1631

/-! §16.4.5, fixed palette. The product domains and the decoder and
label types are definitionally identical on the two sides. Only the
list index and the orientation of the decoding equation change. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631
open InvariantsUniversality.MissingColors InvariantsUniversality.UnequalAxes
universe u

theorem table_value_of_exact {I : Type u} [Nonempty I] (X : I → Type u)
    {κ q : Cardinal.{u}} (h : ExactDecoderNumber (k := κ) (projections X) q) :
    (table X).v κ = ↑q := by
  classical
  obtain ⟨⟨J, L, hJ, hL⟩, hmin⟩ := h
  have attain : (table X).ground κ q.ord := by
    obtain ⟨e⟩ := Cardinal.eq.mp (hJ.trans (mk_ord_toType q).symm)
    apply (table_iff X).mpr
    refine ⟨fun i => L (e.symm i), fun A => ?_⟩
    obtain ⟨j, f, hf⟩ := hL A
    refine ⟨e j, f, fun x => ?_⟩
    change A x = L (e.symm (e j)) (fun i => f i (x i))
    rw [Equiv.symm_apply_apply]
    exact (hf x).symm
  have least : ∀ m : Cardinal.{u}, (table X).ground κ m.ord → q ≤ m := by
    intro m hm
    obtain ⟨F, hF⟩ := (table_iff X).mp hm
    refine (hmin m.ord.ToType F ?_).trans_eq (mk_ord_toType m)
    intro A
    obtain ⟨j, f, hf⟩ := hF A
    exact ⟨j, f, fun x => (hf x).symm⟩
  unfold IU1631.System.v IU1631.System.number
  have ex : ∃ m : Cardinal.{u}, (table X).ground κ m.ord := ⟨q, attain⟩
  rw [dite_eq_left ex]
  apply congrArg
  apply le_antisymm (csInf_le' (s := {m : Cardinal.{u} | (table X).ground κ m.ord}) attain)
  exact le_csInf (s := {m : Cardinal.{u} | (table X).ground κ m.ord}) ex least

theorem groundFixed {κ a : Cardinal.{u}} (h : Arithmetic κ) (n : ℕ)
    (ha : ℵ₀ ≤ a) (hak : a ≤ κ) :
    (table (fun _ : ULift.{u} (Fin (n+2)) => Color a)).v κ =
      ↑(if a ≤ ℵ₁ then (1 : Cardinal.{u}) else Order.succ κ) :=
  table_value_of_exact _ (groundDecoders h n ha hak)

end IU1645
end

#print axioms IU1645.table_value_of_exact
#print axioms IU1645.groundFixed
