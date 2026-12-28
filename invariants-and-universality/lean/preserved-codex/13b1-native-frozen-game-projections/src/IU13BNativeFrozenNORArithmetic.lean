import IU13BNativeNumericNORSemantics

set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge
open IU13B.ModelBT.Wadge.Projective IU13B2.Dyadic.StemCode

variable {M : ZFCModel.{0}} {q A I L K B D z x : M.obj}

theorem nr_read_natural {S k i j : M.obj} (p : Pairing M q) :
    NRRead M q S k i j ↔
      ∃ v u, M.mem v M.omega ∧ M.mem u M.omega ∧ M.mem u S ∧
        M.atPair q (M.ordered i j) v ∧ M.atPair q (M.ordered k v) u := by
  obtain ⟨_,_,pm,_⟩ := p
  constructor
  · rintro ⟨u,hu,_,v,_,rfl,iv,rfl,ku⟩
    exact ⟨v,u,(pair_domain pm iv).2,(pair_domain pm ku).2,hu,iv,ku⟩
  · rintro ⟨v,u,_,_,hu,iv,ku⟩
    exact ⟨u,hu,_,v,_,rfl,iv,rfl,ku⟩

/-- A single real in the ground model encodes the entire frozen NOR
certificate test. The same real is evaluated on arbitrary real inputs
and arbitrary Baire tapes in every receiving model, with the specified
original pairing held fixed. No pointwise persistence of the evaluated
Borel set is claimed here. -/
theorem native_frozen_nor_arithmetic (p : Pairing M q) (c : Codebook M A I z B D)
    (xr : M.mem x A) :
    ∃ S, NRBook M q S A I L K B D z x ∧
      (∀ a b, real M a → M.Map b M.omega M.omega → ∀ sign,
        NumericFrozenTest M q S sign a b ↔ FrozenTest M A I z B D L K x sign a b) ∧
      ∀ (E : ZFCModel.{0}) (e : Inclusion M E), ∀ a b, real E a → E.Map b E.omega E.omega → ∀ sign,
        NumericFrozenTest E (e.j q) (e.j S) sign a b ↔
          FrozenTest E (e.j A) (e.j I) (e.j z) (e.j B) (e.j D)
            (e.j L) (e.j K) (e.j x) sign a b := by
  obtain ⟨S,book⟩ := native_numeric_nor_book (A := A) (I := I) (L := L) (K := K)
    (B := B) (D := D) (z := z) (x := x) p
  refine ⟨S,book,fun _ _ ar bm sign => numeric_frozen_test_iff c xr (nr_rows book) ar bm sign,?_⟩
  intro E e a b ar bm sign
  exact numeric_frozen_test_iff (codebook_image e c) ((e.mem _ _).mpr xr)
    (nr_rows (native_numeric_nor_book_up e p book)) ar bm sign

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate

