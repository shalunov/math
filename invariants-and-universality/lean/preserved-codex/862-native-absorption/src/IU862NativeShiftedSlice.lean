import IU862NativeProjectiveCylinders

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}

def ShiftedRowLaws (M : Model.{u}) (laws : M.obj) : M.obj :=
  InternalGraph M M.omega (fun i => read M laws (S (asN M i)).v)

theorem shiftedRowLaws_graph (laws : M.obj) :
    GraphOn M M.omega (ShiftedRowLaws M laws)
      (fun i => read M laws (S (asN M i)).v) := by
  apply internal_graph_spec
  let i := Num.norm (V.root M)
  exact (V.const laws).rd i.s.v

theorem shiftedRowLaws_read (laws : M.obj) (i : N M) :
    read M (ShiftedRowLaws M laws) i.v = read M laws (S i).v := by
  rw [at_read (shiftedRowLaws_graph laws) i.ok, asN_v]

theorem shiftedRowCylinderMeasures {Borel T one add laws : M.obj}
    (μ : RowCylinderMeasures M Borel T one add laws) :
    RowCylinderMeasures M Borel T one add (ShiftedRowLaws M laws) := by
  refine ⟨?_, μ.has_cyl, ?_, ?_⟩
  · apply maps_of_graph (shiftedRowLaws_graph laws)
    intro i hi
    exact μ.row_maps.2 _ (S (asN M i)).ok
  · intro i
    rw [shiftedRowLaws_read]
    exact μ.mass_one (S i)
  · intro i E F G e f g s d
    rw [shiftedRowLaws_read]
    exact μ.disjoint_add (S i) e f g s d

/-- The genuine punctured tape, in the same model's address pairing. -/
def TailBit (M : Model.{u}) (x : Real M) (k : N M) : N M :=
  bit x (cp (S (lo k)) (hi k))

def TailTape (M : Model.{u}) (x : Real M) : Real M := tape (TailBit M x)

theorem fnTailBit {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} (d : RV A x) :
    FnV A (fun t => TailBit M (x t)) := by
  unfold FnV
  let k := Num.norm (V.last A)
  exact d.up.bit.call (k.lo.s.cp k.hi)

theorem tailTape_bit (x : Real M) (k : N M) :
    bit (TailTape M x) k = TailBit M x k := by
  unfold TailTape
  rw [((fnTailBit (RV.const (A := base M) x)).internal M.empty).bit_tape]
  exact bit_bool _ _

theorem tailTape_paired (x : Real M) (i j : N M) :
    bit (TailTape M x) (cp i j) = bit x (cp (S i) j) := by
  rw [tailTape_bit, TailBit, lo_cp, hi_cp]

/-- A shifted row event uses the original cutoff, rather than erroneously
using the same prefix length in the flattened tail tape. -/
def TailRowMatch (M : Model.{u}) (n i : N M) (t y : Real M) :=
  ∀ j : N M, cp (S i) j < n → bit t (cp i j) = bit y j

theorem tailRowMatch_iff (x y : Real M) (n i : N M) :
    TailRowMatch M n i (TailTape M x) y ↔ RowMatch M n (S i) x y := by
  simp only [TailRowMatch, RowMatch, tailTape_paired]

theorem tailRowMatch_eq_rowEvent (x : Real M) (n i : N M) (y : M.obj) :
    (M.mem y (C M) ∧ TailRowMatch M n i (TailTape M x) (view M y)) ↔
      M.mem y (RowEvent M n (S i) x) := by
  rw [tailRowMatch_iff, rowEvent_spec]

theorem tapePrefix_head_tail (x y : Real M) (n : N M) :
    TapePrefix M n x y ↔
      RowMatch M n 0 x (IU881.row M y 0) ∧
      (∀ i : N M, TailRowMatch M n i (TailTape M x) (IU881.row M y (S i))) := by
  have row_bit (i j : N M) : bit (IU881.row M y i) j = bit y (cp i j) := by
    have q := unflatten_bit y i j
    rwa [at_read (unflatten_graph y) i.ok, asN_v, view_eq] at q
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j hj
      rw [row_bit]
      exact h _ hj
    · intro i
      apply (tailRowMatch_iff x (IU881.row M y (S i)) n i).mpr
      intro j hj
      rw [row_bit]
      exact h _ hj
  · rintro ⟨zero, tail⟩ k hk
    have p : cp (lo k) (hi k) < n := by simpa only [cp_undo_internal] using hk
    rw [← cp_undo_internal k]
    rcases casesN (lo k) with h | ⟨i,h⟩
    · have q := zero (hi k) (by rwa [h] at p)
      rw [h]
      simpa only [row_bit] using q
    · have q := (tailRowMatch_iff x (IU881.row M y (S i)) n i).mp (tail i)
          (hi k) (by rwa [h] at p)
      rw [h]
      simpa only [row_bit] using q

/-- Split off the head of a physical factor graph; only the scalar
associativity needed to change brackets is used. -/
theorem fold_head_tail {T one add mul F G : M.obj}
    (op : ScalarProduct M T one add mul)
    (assoc : ∀ {a b c}, M.mem a T → M.mem b T → M.mem c T →
      Apply2 M mul (Apply2 M mul a b) c = Apply2 M mul a (Apply2 M mul b c))
    (f : Maps M M.omega T F) (g : Maps M M.omega T G)
    (shift : ∀ i : N M, read M G i.v = read M F (S i).v) (n : N M) :
    FoldProduct M T one mul F (S n) =
      Apply2 M mul (read M F (0 : N M).v) (FoldProduct M T one mul G n) := by
  apply D.ind (r:=fun n => FoldProduct M T one mul F (S n) =
      Apply2 M mul (read M F (0 : N M).v) (FoldProduct M T one mul G n)) _ _ _ n
  · let j := Num.norm (V.root M)
    exact (vFoldProduct T one mul (V.const F) j.s).eq
      (vApply2 mul (V.const _) (vFoldProduct T one mul (V.const G) j))
  · rw [fold_succ op f, fold_zero op f, fold_zero op g,
          op.one_mul (f.2 _ (0 : N M).ok), op.mul_one (f.2 _ (0 : N M).ok)]
  · intro k ih
    rw [fold_succ op f, fold_succ op g, ih, shift]
    exact assoc (f.2 _ (0 : N M).ok) (fold_mem op g k) (f.2 _ (S k).ok)

def TailRowWeights (M : Model.{u}) (laws : M.obj) (n : N M) (x : Real M) :=
  ShiftedRowLaws M (RowWeights M laws n x)

theorem tailRowWeights_read (laws : M.obj) (n i : N M) (x : Real M) :
    read M (TailRowWeights M laws n x) i.v =
      read M (read M (ShiftedRowLaws M laws) i.v) (RowEvent M n (S i) x) := by
  rw [TailRowWeights, shiftedRowLaws_read, rowWeights_read, shiftedRowLaws_read]

theorem tailRowWeights_maps {Borel T one add laws : M.obj}
    (μ : RowCylinderMeasures M Borel T one add laws) (n : N M) (x : Real M) :
    Maps M M.omega T (TailRowWeights M laws n x) := by
  apply maps_of_graph (shiftedRowLaws_graph (RowWeights M laws n x))
  intro i _
  exact (rowWeights_maps μ n x).2 _ (S (asN M i)).ok

theorem prefixWeight_head_tail {Borel T one add mul laws : M.obj}
    (op : ScalarProduct M T one add mul)
    (assoc : ∀ {a b c}, M.mem a T → M.mem b T → M.mem c T →
      Apply2 M mul (Apply2 M mul a b) c = Apply2 M mul a (Apply2 M mul b c))
    (μ : RowCylinderMeasures M Borel T one add laws) (n : N M) (x : Real M) :
    PrefixWeight M T one mul laws (S n) x =
      Apply2 M mul (read M (read M laws (0 : N M).v) (RowEvent M (S n) 0 x))
        (FoldProduct M T one mul (TailRowWeights M laws (S n) x) n) := by
  unfold PrefixWeight
  rw [fold_head_tail op assoc (rowWeights_maps μ (S n) x)
    (tailRowWeights_maps μ (S n) x) (fun i => shiftedRowLaws_read _ i) n,
    rowWeights_read]

end IU862.Native.Iteration.Raw
end
