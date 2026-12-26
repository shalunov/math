import API1638
import Supports1638

/-! §16.3.8, lines 3469–3470. Reduce a named family to binary squares
by the repetition and palette arguments of §15.5.2. The tuple of names
must be packed inside the extension, even when no condition decides all
labels of the witnessing maps at once. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1638
open Cardinal IU1632 IU.Root.Packing IU.Root.Ch17.JointGroups
universe u
variable {B X : Type u} [CompleteBooleanAlgebra B]
    {a b τ : Cardinal.{u}} {r : ℕ} {p : B}

/-- Decide the requested finite set of cells below an arbitrary positive
condition. Neither the palette nor the forcing is assumed countable. -/
theorem decide_finite [Nonempty X] (f : Fin r → Index B X) (s : Finset (Fin r))
    (p : B) (hp : ⊥ < p) :
    ∃ (t : Fin r → X) (q : B), ⊥ < q ∧ q ≤ p ∧
      ∀ i ∈ s, q ≤ (f i).piece (t i) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Classical.arbitrary X, p, hp, le_rfl,
      fun i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i s hi ih =>
    obtain ⟨t, q, hq, hqp, ht⟩ := ih
    obtain ⟨y, hy⟩ := IU1631.positivePiece (f := (f i).piece) hq
      (le_top.trans (f i).total.ge)
    refine ⟨fun j => if j = i then y else t j, _, hy, inf_le_left.trans hqp, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · simp only [ite_true]
      exact inf_le_right
    · have hji : j ≠ i := fun e => hi (e ▸ hjs)
      simp only [ite_eq_right hji]
      exact inf_le_left.trans (ht j hjs)

/-- Finite tuples of names are locally ground tuples on a dense set. -/
theorem tuple_total [Nonempty X] (f : Fin r → Index B X) :
    (⨆ t : Fin r → X, ⨅ i, (f i).piece (t i)) = ⊤ := by
  by_contra ne
  obtain ⟨t, q, hq, hqc, ht⟩ := decide_finite f Finset.univ _
    (bot_lt_iff_ne_bot.mpr (mt compl_eq_bot.mp ne))
  have h := le_iSup_of_le (f := fun t : Fin r → X => ⨅ i, (f i).piece (t i)) t
    (le_iInf fun i => ht i (Finset.mem_univ i))
  exact hq.not_ge ((le_inf h hqc).trans_eq inf_compl_eq_bot)

/-- Pack each tuple of names into a single ordinal label. A decision of
the packed label simultaneously gives all original decisions. -/
theorem bundle_labels (hb : ℵ₀ ≤ b) (r : ℕ) :
    ∃ d : Slot b → Fin r → Slot b, ∀ f : Fin r → Index B (Slot b),
      ∃ g : Index B (Slot b), ∀ z i, g.piece z ≤ (f i).piece (d z i) := by
  let : Nonempty (Slot b) := slot_nonempty hb
  let E := toOrdinalSlots (slot_card_power hb r)
  let d := Function.invFun E
  have hd : Function.LeftInverse d E := Function.leftInverse_invFun E.injective
  refine ⟨d, fun f => ?_⟩
  let v := fun z : Slot b => ⨅ i, (f i).piece (d z i)
  have hv : ⊤ ≤ ⨆ z, v z := by
    refine (tuple_total f).ge.trans (iSup_le fun t => le_iSup_of_le (E t) ?_)
    unfold v
    rw [hd t]
  obtain ⟨g, hg⟩ := Index.select v hv
  refine ⟨g, fun z i => ?_⟩
  exact (le_inf le_top le_rfl).trans ((hg z).trans (iInf_le _ i))

/-- Repeat the second coordinate and unpack its labels in the host.
No additional host index is needed. -/
theorem reduce_arity (hr : 2 ≤ r) (hb : ℵ₀ ≤ b) (h : Budget p r a b X τ) :
    Budget p 2 a b X τ := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have h01 : i₁ ≠ i₀ := fun e => Nat.one_ne_zero (congrArg Fin.val e)
  obtain ⟨d, hd⟩ := bundle_labels (B := B) hb r
  let expand (t : Fin 2 → Slot b) (i : Fin r) :=
    if i = i₀ then d (t 0) i else d (t 1) i
  obtain ⟨J, hJ, H, hH⟩ := h
  refine ⟨J, hJ, fun j t => H j (expand t), ?_⟩
  intro A q hq hqp
  let A' : Named B r a X := fun y => A (twoRecord (y i₀) (y i₁))
  obtain ⟨j, f, s, hs, hsq, hf⟩ := hH A' q hq hqp
  choose g hg using fun y => hd (fun i => f i y)
  refine ⟨j, fun _ => g, s, hs, hsq, ?_⟩
  intro x t z v hv ht hz
  let y := fun i : Fin r => if i = i₀ then x 0 else x 1
  refine hf y (expand t) z v hv ?_ ?_
  · intro i
    by_cases hi : i = i₀
    · simp only [y, expand, ite_eq_left hi]
      exact (ht 0).trans (hg (x 0) (t 0) i)
    · simp only [y, expand, ite_eq_right hi]
      exact (ht 1).trans (hg (x 1) (t 1) i)
  · simpa only [A', y, ite_eq_left rfl, ite_true, ite_eq_right h01, twoRecord_eta] using hz

/-- Any two colours can be selected in advance. Project all original
outputs back to those colours and encode the requested bits forward. -/
theorem reduce_palette (hX : (2 : Cardinal.{u}) ≤ #X) (h : Budget p r a b X τ) :
    Budget p r a b Bitslot.{u} τ := by
  have he : #(Bitslot.{u}) ≤ #X := by simpa using hX
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp he
  let d := Function.invFun e
  have hd : Function.LeftInverse d e := Function.leftInverse_invFun e.injective
  obtain ⟨J, hJ, H, hH⟩ := h
  refine ⟨J, hJ, fun j t => recolorIndex d (H j t), ?_⟩
  intro A q hq hqp
  obtain ⟨j, f, s, hs, hsq, hf⟩ := hH (fun x => recolorIndex e (A x)) q hq hqp
  refine ⟨j, f, s, hs, hsq, ?_⟩
  intro x t z v hv ht hz
  have henc : v ≤ (recolorIndex e (A x)).piece (e z) :=
    le_iSup_of_le ⟨z, rfl⟩ hz
  exact le_iSup_of_le ⟨e z, hd z⟩ (hf x t (e z) v hv ht henc)

theorem reduce_binary (hr : 2 ≤ r) (hb : ℵ₀ ≤ b) (hX : (2 : Cardinal.{u}) ≤ #X)
    (p : B) (h : Budget p r a b X τ) : Budget p 2 a b Bitslot.{u} τ :=
  reduce_palette hX (reduce_arity hr hb h)

end IU1638
end

#print axioms IU1638.decide_finite
#print axioms IU1638.tuple_total
#print axioms IU1638.bundle_labels
#print axioms IU1638.reduce_arity
#print axioms IU1638.reduce_palette
#print axioms IU1638.reduce_binary
