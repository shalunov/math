import BorelBridge1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (U : Space M) {X Y Z W D A B E P G K F S H I L R J Q V T C O a b c n i j k m x y z w : ZFSet.{u}}

def PieceMatrix (M Y W : ZFSet.{u}) := relation grid (prod Y Y) (fun s z =>
  ∃ j ∈ M, ∃ k ∈ M, ∃ x ∈ M, ∃ y ∈ M,
    s = pair j k ∧ z = pair x y ∧ ClosedPiece M omega digits ∅ one W j k x y)

include U in
theorem matrix_pieces (wm : omega ∈ M) (dm : digits.{u} ∈ M) (ym : Y ∈ M) (m : W ∈ M) :
    PieceMatrix M Y W ∈ M := by
  have v := (((two (U.down dm one_digit) m).cons (U.down dm zero_digit)).cons dm).cons wm
  have s := (v.cons (U.prod ym ym)).cons (U.prod wm wm)
  exact relation_mem U (U.prod wm wm) (U.prod ym ym) v
    (Test.ex (Test.ex (Test.ex (Test.ex
      ((Test.pairIs U Slot.new.up.up.up Slot.new.up.up Slot.new.up.up.up.up.up).and
        ((Test.pairIs U Slot.new.up Slot.new Slot.new.up.up.up.up).and
          (Test.ex ((tupleTest U Slot.new.up.up.up.up Slot.new.up.up.up Slot.new
            (parameter s 6).up.up.up.up.up.up.up).and
            (hitTest U (parameter s 2).up.up.up.up.up.up.up (parameter s 3).up.up.up.up.up.up.up
              (parameter s 4).up.up.up.up.up.up.up (parameter s 5).up.up.up.up.up.up.up
              Slot.new Slot.new.up.up Slot.new.up))).not))))))

include U in
theorem matrix_pieces_eq (wm : omega ∈ M) (ym : Y ∈ M)
    (r : j ∈ omega) (s : k ∈ omega) (i : x ∈ Y) (l : y ∈ Y) :
    pair (pair j k) (pair x y) ∈ PieceMatrix M Y W ↔ ClosedPiece M omega digits ∅ one W j k x y := by
  refine ⟨?_,fun t => rel_mem.mpr ⟨pair_mem_prod.mpr ⟨r,s⟩,pair_mem_prod.mpr ⟨i,l⟩,_,
    U.down wm r,_,U.down wm s,_,U.down ym i,_,U.down ym l,rfl,rfl,t⟩⟩
  intro t
  obtain ⟨_,_,_,_,_,_,_,_,_,_,a,b,c⟩ := rel_mem.mp t
  obtain ⟨rfl,rfl⟩ := pair_inj.mp a
  obtain ⟨rfl,rfl⟩ := pair_inj.mp b
  exact c

def ClosedSquare (Y A : ZFSet.{u}) :=
  letI : TopologicalSpace ↥Y := realTop Y
  IsClosed {p : ↥Y × ↥Y | pair p.1.val p.2.val ∈ A}

section
local instance : TopologicalSpace ↥Y := realTop Y

theorem closed_event (Y : ZFSet.{u}) (s : W ⊆ Events M) (j k : ZFSet.{u}) :
    letI : TopologicalSpace ↥Y := realTop Y
    IsClosed {p : ↥Y × ↥Y | ClosedPiece M omega digits ∅ one W j k p.1.val p.2.val} := by
  let _ : TopologicalSpace ↥Y := realTop Y
  let A := {p : ↥Y × ↥Y | ∃ C ∈ M, tuple j k C ∈ W ∧ Hit omega digits ∅ one C p.1.val p.2.val}
  change IsClosed Aᶜ
  apply IsOpen.isClosed_compl
  simp only [A,Set.ofPred_exists,Set.ofPred_and]
  apply isOpen_iUnion
  intro C
  by_cases m : C ∈ M
  · by_cases n : tuple j k C ∈ W
    · simp only [m,n,Set.ofPred_true,Set.univ_inter]
      exact cylinder_open Y (M := M) (pair_mem_prod.mp (pair_mem_prod.mp (s n)).2).2
    simp [n]
  simp [m]

include U in
theorem closed_section (wm : omega ∈ M) (p : Pow M omega Y)
    (vm : V ∈ M) (f : Injects (prod grid omega) omega V) (s : W ⊆ Events M)
    (g : pair n i ∈ grid) (t : ∀ x ∈ Y, ∀ y ∈ Y, pair x y ∈ A ↔
      ClosedPiece M omega digits ∅ one W j k (SliceCode V x (pair n i)) y) :
    ClosedSquare Y A := by
  have h := slice_in U wm p vm g
  let R := fun (p : ↥Y × ↥Y) => ((⟨_,h p.1⟩ : ↥Y),p.2)
  have c : Continuous R :=
    ((continuous_slice f g h).comp continuous_fst).prodMk continuous_snd
  have eq : {p : ↥Y × ↥Y | pair p.1.val p.2.val ∈ A} = R ⁻¹'
      {p : ↥Y × ↥Y | ClosedPiece M omega digits ∅ one W j k p.1.val p.2.val} :=
    Set.ext (fun p => t _ p.1.property _ p.2.property)
  unfold ClosedSquare
  rw [eq]
  exact (closed_event Y s j k).preimage c
end

end IU1634.Internal
