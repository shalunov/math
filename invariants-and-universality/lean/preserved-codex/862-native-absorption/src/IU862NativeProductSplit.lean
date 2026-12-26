import IU862NativeProductGeometry

/-! One genuine binary refinement of the actual finite product cylinders:
exactly the row at the paired address changes. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000

def ChildTape (M : Model.{u}) (x : Real M) (n b : N M) :=
  tape fun j => if j = n then bool b else bit x j

theorem child_tape_bit (x : Real M) (n b j : N M) :
    bit (ChildTape M x n b) j = if j = n then bool b else bit x j := by
  have d : FnV (base M) (fun _ => fun j => if j = n then bool b else bit x j) := by
    unfold FnV
    let i := Num.norm (V.last (base M))
    exact Num.cond (i.eq (Num.const n)) (Num.const (bool b)) ((RV.const x).bit.call i)
  rw [ChildTape,(d.internal M.empty).bit_tape]
  split
  · by_cases e : b = 0
    · simp [IU823FO.bool,e]
    · simp [IU823FO.bool,e,nz]
  · exact bit_bool _ _

theorem child_tape_prefix (x : Real M) (n b : N M) :
    TapePrefix M n x (ChildTape M x n b) := by
  intro j h
  rw [child_tape_bit,ite_eq_right (ne_of_lt h)]

theorem rowEvent_step_unaffected (x : Real M) {n i : N M} (h : i ≠ lo n) (b : N M) :
    RowEvent M (S n) i (ChildTape M x n b) = RowEvent M n i x := by
  apply M.ext
  intro r
  rw [rowEvent_spec,rowEvent_spec]
  apply and_congr_right
  intro _
  constructor
  · intro q j e
    exact ((child_tape_prefix x n b _ e).trans (q j (ltS.mpr (.inr e))))
  · intro q j e
    obtain a|a := ltS.mp e
    · exact (h (by rw [← a,lo_cp])).elim
    · exact ((child_tape_prefix x n b _ a).symm.trans (q j a))

theorem rowEvent_step_active (x : Real M) (n b : N M) (r : M.obj) :
    M.mem r (RowEvent M (S n) (lo n) (ChildTape M x n b)) ↔
    M.mem r (RowEvent M n (lo n) x) ∧ bit (view M r) (hi n) = bool b := by
  rw [rowEvent_spec,rowEvent_spec]
  constructor
  · rintro ⟨h,q⟩
    have y := q (hi n) (by rw [cp_undo_internal]; exact next n)
    rw [cp_undo_internal,child_tape_bit,ite_eq_left rfl] at y
    exact ⟨⟨h,fun j e => (child_tape_prefix x n b _ e).trans (q j (ltS.mpr (.inr e)))⟩,y.symm⟩
  · rintro ⟨⟨h,q⟩,a⟩
    refine ⟨h,?_⟩
    intro j w
    obtain eq|lt := ltS.mp w
    · have jj : j = hi n := by rw [← eq,hi_cp]
      rw [eq,jj,child_tape_bit,ite_eq_left rfl,a]
    · exact (child_tape_prefix x n b _ lt).symm.trans (q j lt)

theorem two_bits (x : Real M) (i : N M) : bit x i = 0 ∨ bit x i = 1 := by
  unfold bit
  split <;> simp

theorem rowEvent_binary_partition (x : Real M) (n : N M) (r : M.obj) :
    M.mem r (RowEvent M n (lo n) x) ↔
      M.mem r (RowEvent M (S n) (lo n) (ChildTape M x n 0)) ∨
      M.mem r (RowEvent M (S n) (lo n) (ChildTape M x n 1)) := by
  simp only [rowEvent_step_active,← and_or_left]
  constructor
  · intro h
    have q := two_bits (view M r) (hi n)
    simp [IU823FO.bool,nz] at q ⊢
    exact ⟨h,q⟩
  · exact And.left

theorem rowEvent_binary_disjoint (x : Real M) (n : N M) (r : M.obj) :
    ¬ (M.mem r (RowEvent M (S n) (lo n) (ChildTape M x n 0)) ∧
       M.mem r (RowEvent M (S n) (lo n) (ChildTape M x n 1))) := by
  simp only [rowEvent_step_active]
  rintro ⟨⟨_,h⟩,_,q⟩
  exact (@nz M) (by simpa [IU823FO.bool,nz] using q.symm.trans h)

def TapeCylinder (M : Model.{u}) (n : N M) (x : Real M) :=
  collect M fun y => M.mem y (C M) ∧ TapePrefix M n x (view M y)

theorem dTapePrefix {Γ : Type u} {A : Ctx M Γ} {n : Γ → N M} {x y : Γ → Real M}
    (dn : Num A n) (dx : RV A x) (dy : RV A y) :
    D A (fun t => TapePrefix M (n t) (x t) (y t)) := by
  apply D.allN
  let k := Num.norm (V.last A)
  exact (k.lt dn.up).imp ((dx.up.bit.call k).eq (dy.up.bit.call k))

theorem tapeCylinder_spec (n : N M) (x : Real M) (y : M.obj) :
    M.mem y (TapeCylinder M n x) ↔ M.mem y (C M) ∧ TapePrefix M n x (view M y) :=
  collect_spec _ (sep _ (dTapePrefix (Num.const n) (RV.const x) (RV.view (V.root M)))) _

theorem row_column_prefix (i : N M) (x : Real M) (n j : N M)
    (hn : cp i j = n) : RowEvent M n i x = TapeCylinder M j (IU881.row M x i) := by
  apply M.ext
  intro r
  rw [rowEvent_spec,tapeCylinder_spec]
  apply and_congr_right
  intro _
  have rb (k : N M) : bit (IU881.row M x i) k = bit x (cp i k) := by
    unfold bit
    by_cases h : M.mem (cp i k).v x.v
    · rw [ite_eq_left ((IU881.row_spec x i k).mpr h),ite_eq_left h]
    · rw [ite_eq_right (fun a => h ((IU881.row_spec x i k).mp a)),ite_eq_right h]
  constructor
  · intro h k hk
    rw [rb]
    exact h k (hn ▸ cp_col_strict _ hk)
  · intro h k hk
    have kj : k < j := (split_lt k j).resolve_right fun e => by
      rcases e with eq|lt
      · exact ir _ (hn.symm ▸ (eq ▸ hk))
      · exact ir _ (IU823FO.trans (cp_col_strict i lt) (hn.symm ▸ hk))
    exact (rb _).symm.trans (h k kj)

/-- Column cutoffs are actual internal naturals, including at nonstandard
depth, and do not use an externally finite set of rows. -/
theorem rowEvent_is_cylinder (n i : N M) (x : Real M) :
    ∃ j : N M, RowEvent M n i x = TapeCylinder M j (IU881.row M x i) := by
  let p : N M → Prop := fun j => n ≤ cp i j
  have hd : D (base M) (fun a => p (asN M a)) :=
    (Num.const n).le ((Num.const i).cp (Num.norm (V.root M)))
  obtain ⟨B,b⟩ := sep M.omega hd
  have hmem (k : N M) : M.mem k.v B ↔ p k := by rw [b,asN_v,and_iff_right k.ok]
  obtain ⟨o,ho,min⟩ := M.foundation B (fun e => M.empty_spec _ (e ▸ (hmem n).mpr (cpR i n)))
  let j : N M := ⟨o,((b o).mp ho).1⟩
  have hj := (hmem j).mp ho
  have least (k : N M) (h : k < j) : ¬ p k := fun w => min k.v h ((hmem k).mpr w)
  have bound (k : N M) : cp i k < n ↔ k < j := by
    constructor
    · intro h
      apply (split_lt k j).resolve_right
      rintro (rfl|lt)
      · exact nlt hj h
      · exact nlt (ll hj (.inr (cp_col_strict _ lt))) h
    · intro h
      exact (split_lt (cp i k) n).resolve_right (least k h)
  refine ⟨j,M.ext _ _ ?_⟩
  intro r
  rw [rowEvent_spec,tapeCylinder_spec]
  apply and_congr_right
  intro _
  have rb (k : N M) : bit (IU881.row M x i) k = bit x (cp i k) := by
    unfold bit
    by_cases h : M.mem (cp i k).v x.v
    · rw [ite_eq_left ((IU881.row_spec x i k).mpr h),ite_eq_left h]
    · rw [ite_eq_right (fun a => h ((IU881.row_spec x i k).mp a)),ite_eq_right h]
  exact ⟨fun h k hk => (rb _).trans (h _ ((bound _).mpr hk)),
    fun h k hk => (rb _).symm.trans (h _ ((bound _).mp hk))⟩

end IU862.Native.Iteration.Raw
end
