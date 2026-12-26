import IU1637Ordinal

/-!
# From a family of κ-valued square decoders to a binary cover

This is a companion to the binary relation argument. Here the input
covers every κ-valued array. We use the §16.3.1 family-to-list theorem
and test for one fixed output colour. A second colour codes false.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

universe u
namespace IU1637.Normal
open Cardinal Order EastonGround EastonBV EastonBV.Name IU1637Cohen IU1631 IU1632

variable {P : Type u} [Preorder P] {lam κ μ : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "N" => Name (PosetRO P)

/-- Independent row and column labels, both on the guest ordinal. -/
def square (lam : Cardinal.{u}) : IU1631.System.{u} :=
  IU1631.table (fun _ : ULift.{u} Bool => Carrier lam)

private def axes {X : Type u} (a b : X) (s : ULift.{u} Bool) : X :=
  if s.down then b else a

private def site (i j : Carrier lam) : (square lam).Entry :=
  ⟨PUnit.unit, axes i j⟩

/-- Mixing two distinct checked colours codes an arbitrary Boolean value. -/
private theorem two_colours (a b : Carrier κ) (hne : a ≠ b) (v : B) :
    ∃ y : N, mem y (check (ordPreset κ.ord)) = ⊤ ∧ beq y (checked B a) = v := by
  let w (s : ULift.{u} Bool) : B := if s.down then v else vᶜ
  let z (s : ULift.{u} Bool) : N := checked B (axes b a s)
  let y := mix w z
  have sep (i j : ULift.{u} Bool) (h : i ≠ j) : Disjoint (w i) (w j) := by
    rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩
    · exact (h rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (h rfl).elim
  have ht : v ≤ beq y (checked B a) := mix_at w z sep ⟨true⟩
  have hf : vᶜ ≤ beq y (checked B b) := mix_at w z sep ⟨false⟩
  refine ⟨y, top_unique ?_, le_antisymm ?_ ht⟩
  · rw [← sup_compl_eq_top (x := v)]
    exact sup_le
      ((le_inf (ht.trans_eq (beq_symm _ _)) (le_top.trans
        (checkedRoster_mem_at κ.ord a).ge)).trans (mem_congr_item _ _ _))
      ((le_inf (hf.trans_eq (beq_symm _ _)) (le_top.trans
        (checkedRoster_mem_at κ.ord b).ge)).trans (mem_congr_item _ _ _))
  · rw [← compl_le_compl_iff_le]
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    have h := (inf_le_inf_right (beq y (checked B a)) (hf.trans_eq (beq_symm _ _))).trans
      (beq_trans (checked B b) y (checked B a))
    unfold checked at h
    rw [check_beq, ite_eq_right (fun e => hne (ordLabel_inj _ _ _ e).symm)] at h
    exact h

private theorem two_colour_target (a b : Carrier κ) (hne : a ≠ b) (A : Table P lam) :
    ∃ X : N, typed (square lam).Entry κ X = ⊤ ∧
      ∀ i j : Carrier lam, beq (Raw.read X (site i j)) (checked B a) = A i j := by
  choose f hf he using fun x : (square lam).Entry =>
    two_colours a b hne (A (x.2 ⟨false⟩) (x.2 ⟨true⟩))
  refine ⟨graph f, graph_typed f hf, fun i j => ?_⟩
  have h := local_beq (graph_read f (site i j)).ge (checked B a)
  rw [top_inf_eq, top_inf_eq] at h
  exact h.trans (he (site i j))

/-- When the decoder outputs y, its test for a fixed colour has the
Boolean value of equality to that colour. Both implications are local. -/
private theorem decoder_test {I : Type u} {D y z : N} {t : I → N} {r : B}
    (hd : r ≤ decoderTruth I κ D) (ht : r ≤ tupleType κ t) (hy : r ≤ atTuple D t y) :
    r ≤ LockedRows.biimp (beq y z) (atTuple D t z) := by
  refine le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
  · exact IU1631.transport (le_top.trans (beq_refl _).ge)
      (fun _ => le_top.trans (beq_refl _).ge) inf_le_right (inf_le_left.trans hy)
  · exact decoder_unique (inf_le_left.trans hd) (inf_le_left.trans ht)
      (inf_le_left.trans hy) inf_le_right

private noncomputable def testTable (a : Carrier κ) (D : N) : Table P κ :=
  fun k l => atTuple D (fun s => checked B (axes k l s)) (checked B a)

/-- On a Boolean piece supporting one witness, complete its two ordinal
maps and evaluate the decoder at every pair of possible label values. -/
private theorem witness_table {r : B} {L X F : N} {m : Carrier μ}
    {A : Table P lam} {a : Carrier κ}
    (hd : r ≤ decoderTruth (ULift.{u} Bool) κ (Raw.read L (m, (PUnit.unit : (square lam).decoder))))
    (ht : ∀ i j : Carrier lam, beq (Raw.read X (site i j)) (checked B a) = A i j)
    (hw : r ≤ (square lam).witness κ (τ := μ.ord) L X m F) :
    ∃ U V : Labels P lam κ,
      r ≤ matchesTable A (testTable a (Raw.read L (m, (PUnit.unit : (square lam).decoder)))) U V := by
  have hf : r ≤ typed (square lam).Key κ F := hw.trans inf_le_left
  let D := Raw.read L (m, (PUnit.unit : (square lam).decoder))
  let key (s : ULift.{u} Bool) (i : Carrier lam) : (square lam).Key := ⟨s, i⟩
  let lab (s : ULift.{u} Bool) : Labels P lam κ :=
    ⟨fun i => (array a hf (key s i)).piece, fun i => (array a hf (key s i)).total,
      fun i _ _ h => (array a hf (key s i)).apart h⟩
  have cell (s : ULift.{u} Bool) (i : Carrier lam) (k : Carrier κ) :
      r ⊓ (lab s).cell i k ≤ beq (Raw.read F (key s i)) (checked B k) := by
    change r ⊓ (array a hf (key s i)).piece k ≤ _
    rw [← denote_at]
    exact (inf_le_inf_right _ (array_at a hf _)).trans (beq_trans _ _ _)
  refine ⟨lab ⟨false⟩, lab ⟨true⟩, le_iInf fun i => le_iInf fun j =>
    le_iInf fun k => le_iInf fun l => le_himp_iff.mpr ?_⟩
  let c := r ⊓ ((lab ⟨false⟩).cell i k ⊓ (lab ⟨true⟩).cell j l)
  let t (s : ULift.{u} Bool) := checked B (axes k l s)
  let x := site i j
  have hs (s : ULift.{u} Bool) :
      c ≤ beq (Raw.read F ((square lam).key x s)) (t s) := by
    rcases s with ⟨_ | _⟩
    · exact (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (cell ⟨false⟩ i k)
    · exact (le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (cell ⟨true⟩ j l)
  have hy : c ≤ atTuple D t (Raw.read X x) :=
    IU1631.transport (le_top.trans (beq_refl _).ge) hs (le_top.trans (beq_refl _).ge)
      (inf_le_left.trans ((hw.trans inf_le_right).trans (iInf_le _ x)))
  have hty : c ≤ tupleType κ t := le_iInf fun s =>
    le_top.trans (checkedRoster_mem_at κ.ord (axes k l s)).ge
  rw [← ht i j]
  exact decoder_test (inf_le_left.trans hd) hty hy

/-- Flatten the original κ-valued family once. A single list and a
single refinement give a binary cover for every Boolean guest square. -/
theorem system_list_covers {p : P} {M : N} (hκ : ℵ₀ ≤ κ)
    (hm : condition p ≤ (square lam).familyCovers κ μ M) :
    ∃ q : P, q ≤ p ∧ ∃ H : Carrier μ → Table P κ, Covers lam q H := by
  have hp : ⊥ < condition p := bot_lt_iff_ne_bot.mpr (condition_nonzero p)
  have hlist := IU1631.System.family_to_list hp hm
  obtain ⟨q, hq, L, hl⟩ := condition_choose hlist
  have : Nontrivial (Carrier κ) := Cardinal.one_lt_iff_nontrivial.mp
    ((one_lt_aleph0.trans_le hκ).trans_eq (mk_ord_toType κ).symm)
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Carrier κ)
  let d : (square lam).decoder := PUnit.unit
  let H (m : Carrier μ) := testTable a (Raw.read L (m, d))
  refine ⟨q, hq, H, fun A => ?_⟩
  obtain ⟨X, ht, he⟩ := two_colour_target a b hab A
  have hc := le_himp_iff.mp ((hl.trans inf_le_right).trans (iInf_le _ X))
  rw [ht, inf_top_eq] at hc
  apply (le_inf le_rfl hc).trans
  rw [inf_iSup_eq]
  refine iSup_le fun m => le_iSup_of_le m ?_
  rw [inf_iSup_eq]
  refine iSup_le fun F => ?_
  have hd := (((hl.trans inf_le_left).trans inf_le_right).trans (iInf_le _ m)).trans (iInf_le _ d)
  obtain ⟨U, V, hUV⟩ := witness_table (L := L) (m := m) (F := F)
    (inf_le_left.trans hd) he inf_le_right
  exact le_iSup_of_le U (le_iSup_of_le V hUV)

#print axioms axes
#print axioms site
#print axioms two_colours
#print axioms two_colour_target
#print axioms decoder_test
#print axioms testTable
#print axioms witness_table

end IU1637.Normal
