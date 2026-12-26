import JumpFrame

open Set Filter Function TopologicalSpace MeasureTheory
open scoped Topology
open InvariantsUniversality.LeastSupports.IdealField

namespace InvariantsUniversality.LeastSupports.IdealJumpPortable

variable {J : Set ℕ} {Y P : Type} [MetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : ℕ ≃ (J × ℕ) × ℕ}
    {a : Plan e Y P} {n : ℕ}

abbrev Live {L Y P : Type} [Countable L] [MetricSpace Y] [MeasurableSpace Y]
    {e : ℕ ≃ (L × ℕ) × ℕ} (a : Plan e Y P) (n : ℕ) := {j : P // a.start j ≤ n}

/-- Use every active field and every active cylinder in a single
finite bank, including the empty bank before the first start. -/
theorem simultaneous (hJ : J = {0} ∨ J = univ) (l : Frame a n)
    (s : SlotIndex J) (hfresh : s ∉ l.used) (A : Set (Reduced s))
    (hA : IsClopen A) (hne : A.Nonempty) (hsub : redact s ⁻¹' A ⊆ l.base)
    (hst : ∀ d ∈ A, ∀ t, tailAction s d t ∈ A)
    (α : Ordinal.{0}) (ha : (Iio α).Countable) :
    ¬ IsMeagre (redact s ⁻¹' A ∩ {d | ∀ j : Live a n,
      patch a.W l.cols l.roster l.U l.p α j.val d ∩
      patch a.W l.cols l.roster l.U l.p α j.val (slotTranslate s d) ∉ a.I d.1}) := by
  classical
  let _ : Finite (Live a n) := a.finite n
  let _ := Fintype.ofFinite (Live a n)
  let q := (Fintype.equivFin (Live a n)).symm
  let r := fun i => (q i).val
  let c (d : Reduced s) := l.cols (pack s (d,fun _ => false))
  have cont (i : l.ι) : Continuous (fun d => c d i) :=
    (l.cont i).comp ((pack s).continuous.comp (continuous_id.prodMk continuous_const))
  have read (d : Reduced s) (t : Shift) : l.cols (pack s (d,t)) = c d := by
    apply l.ignore (pack s (d,t)) (pack s (d,fun _ => false)) rfl
    intro j hj
    have hjs : j ≠ s := fun h => hfresh (h ▸ hj)
    exact (pack_other s d t ⟨j,hjs⟩).trans (pack_other s d (fun _ => false) ⟨j,hjs⟩).symm
  have he : l.cols = c ∘ redact s := by
    funext d
    obtain ⟨⟨b,t⟩,rfl⟩ := (pack s).surjective d
    rw [comp_apply,redact_pack,read]
  have pos : ∀ᶠ d in residual (Reduced s), d ∈ A →
      d ∈ patchTest a.I Prod.fst a.W c (l.roster ∘ r) (l.U ∘ r) (l.p ∘ r) α := by
    have h (i) := TauCeti.eventually_eventually_left_of_mem_residual
      ((tendsto_residual_of_isOpenMap (pack s).continuous (pack s).isOpenMap).eventually
        (l.current (r i) (q i).property α ha))
    filter_upwards [eventually_all.mpr h] with d hd
    intro hdA i
    obtain ⟨t,ht⟩ := (dense_of_mem_residual (hd i)).nonempty
    have hbase : pack s (d,t) ∈ l.base := hsub (by rwa [mem_preimage,redact_pack])
    simpa only [patch,comp_apply,read,pack_base] using ht hbase
  intro hm
  apply bank_split s hJ a.ideal a.test a.ccc a.inv cont
    (U := l.U ∘ r) (fun i => l.opened (r i)) hA hne hst ha pos
  rw [he] at hm
  refine hm.mono ?_
  rintro d ⟨hd,ht⟩
  refine ⟨hd,fun j => ?_⟩
  obtain ⟨i,rfl⟩ := q.surjective j
  exact ht i

/-- One clopen base and one mark serve the entire simultaneous roster. -/
theorem refine_all (hJ : J = {0} ∨ J = univ) (l : Frame a n) :
    ∃ (s : SlotIndex J) (k : ℕ) (C : Set (Parameters J))
      (T : Live a n → Set Y) (f : Live a n → l.ι × Bool → ℕ),
      s.1 = (e n).1 ∧ max n l.cap ≤ s.2.1 ∧ s ∉ l.used ∧ s.2.1 ≤ k ∧
      IsClopen C ∧ C.Nonempty ∧ C ⊆ l.base ∧
      (∀ d ∈ C, slotShift s d.2 s.1 k = true) ∧
      (∀ j, IsOpen (T j) ∧ closure (T j) ⊆ l.U j.val ∧
        ∀ y ∈ T j, ∀ z ∈ T j, dist y z < 1 / ((n:ℝ)+1)) ∧
      ∀ α : Ordinal.{0}, (Iio α).Countable → ∀ᶠ d in residual (Parameters J), d ∈ C →
        ∀ j : Live a n, patch a.W (doubleColumns s l.cols) (doubleRoster l.roster)
          (fun _ => T j) (fun _ i => child (l.p j.val i.1) (f j i)) α j.val d ∉ a.I d.1 := by
  let _ := l.fin
  let _ : Finite (Live a n) := a.finite n
  obtain ⟨s,hs,ht,hf,A,hA,hne,hsub,hst⟩ :=
    fresh_box (e n).1 (max n l.cap) l.used l.clopen.isOpen l.ne
  have hε : 0 < 1 / ((n:ℝ)+1) :=
    one_div_pos.2 (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
  obtain ⟨T,f,C,k,hT,hC,hCne,hCA,hk,hmark,_,hgen⟩ :=
    marked_refinement (κ := Live a n) (S := fun j => l.roster j.val)
      (p := fun j => l.p j.val) (U := fun j => l.U j.val) s a.ideal a.test l.cont
      (fun j => l.opened j.val) (hA.isOpen.preimage (continuous_redact s))
      (simultaneous hJ l s hf A hA hne hsub hst) hε
  exact ⟨s,k,C,T,f,hs,ht,hf,hk,hC,hCne,hCA.trans hsub,hmark,hT,hgen⟩

end InvariantsUniversality.LeastSupports.IdealJumpPortable
