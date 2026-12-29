import RR.ModelColumns

/-! At a fixed horizon the fair price conditional on an output prefix
has one common denominator 2^n. Thus the one-bit increment identity
can be written using only internal additions, without signed division.
Neither splice convergence nor an external sigma-algebra is required. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Consumer
universe u
variable {M : Model.{u}}
open Classical Computes Listing
set_option maxHeartbeats 2800000
set_option maxRecDepth 4500
variable {U B X Y R r s D E H : Real M} {g a : Real M → Real M} {p q : Op M} {j k n m : N M}

def Window (U : Real M) (j n m : N M) (a y : Real M) :=
  Agree a y m ∧ stage U j n y

def price (U : Real M) (j n m : N M) (a : Real M) :=
  stretch (size (Window U j n m a) n) m

theorem windowR (U : Real M) (j n m : N M) (a : Real M) :
    Region M (Window U j n m a) :=
  fun y => (agreeD (RV.const a) y (Num.const _)).and (stageR _ _ _ y)

theorem windowL (l : m ≤ n) (U : Real M) (j : N M) (a : Real M) :
    Local n (Window U j n m a) :=
  fun y z e h => ⟨fun i t => (h.1 _ t).trans (e i (tll t l)),stageL _ _ _ y z e h.2⟩

theorem price_start (b : Budget U) (j n m : N M) (a : Real M) :
    stretch (price U j n m a) (S j) ≤ stretch (pow n) m := by
  have e := size_mono (windowR U j n m a) (stageR U j n) n (fun _ h => h.2)
  rw [price,stretch_swap]
  exact stretch_mono _ (ll (stretch_mono _ e) (b j n))

theorem price_end (U : Real M) (j n : N M) (a : Real M) :
    price U j n n a = if stage U j n a then pow n else 0 := by
  unfold price
  split
  · rename_i h
    have d : size (Window U j n n a) n = 1 := by
      apply Card.value
      apply Card.one (a:=Cyl a n)
      exact fun _ => ⟨fun ⟨_,v,g,_⟩ => v.trans (cyl_eq g).symm,
        fun t => ⟨a,t,(fun _ _ => rfl),h⟩⟩
    rw [d]
    rfl
  rename_i h
  have d : size (Window U j n n a) n = 0 := by
    apply Card.value
    apply Card.zero
    exact fun _ ⟨y,_,g,t⟩ => h (stageL U j n y a (fun i e => (g i e).symm) t)
  rw [d,zero_stretch]

theorem price_open (U : Real M) (j : N M) (a : Real M) :
    OpenAt U j a ↔ ∃ n, price U j n n a = pow n := by
  rw [covered]
  apply exists_congr
  intro n
  rw [price_end]
  split
  · exact iff_of_true (by assumption) rfl
  exact iff_of_false (by assumption) (ne_of_lt (pow_pos _))

def branchCost (U : Real M) (j n m : N M) (a : Real M) (i : N M) :=
  stretch (size (fun y => bit y m = i ∧ Window U j n m a y) n) m

theorem branch_split (l : S m ≤ n) (U : Real M) (j : N M) (a : Real M) :
    price U j n m a = plus (branchCost U j n m a 0) (branchCost U j n m a 1) := by
  have t := ll (.inr (next _)) l
  have d (i : N M) : Region M (fun y => bit y m = i ∧ Window U j n m a y) :=
    fun y => ((bitD y (Num.const m)).eq (Num.const i)).and (windowR _ _ _ _ _ y)
  have v : Local n (fun y => bit y m = 0 ∧ Window U j n m a y) :=
    fun y z e h => ⟨(e _ (Sle.mp l)).symm.trans h.1,windowL t _ _ _ y z e h.2⟩
  rw [price,branchCost,branchCost,← stretch_add]
  apply congrArg (fun k => stretch k m)
  apply size_add (d 0) (d 1) v
  · exact fun _ u z => nz (z.1.symm.trans u.1)
  intro y
  exact ⟨fun u => (show bit y m = 0 ∨ bit y m = 1 from by unfold bit; split <;> simp).imp
    (fun z => ⟨z,u⟩) (fun z => ⟨z,u⟩),fun z => z.elim And.right And.right⟩

theorem branch_selected (U : Real M) (j n m : N M) (a : Real M) :
    price U j n (S m) a = ev (branchCost U j n m a (bit a m)) := by
  have d : Window U j n (S m) a =
      (fun y => bit y m = bit a m ∧ Window U j n m a y) := by
    funext y
    apply propext
    constructor
    · exact fun h => ⟨(h.1 _ (next _)).symm,h.1.mono (.inr (next _)),h.2⟩
    rintro ⟨e,b,u⟩
    refine ⟨fun i l => ?_,u⟩
    rcases ltS.mp l with rfl|t
    · exact e.symm
    exact b _ t
  rw [price,d,stretch_s]
  rfl

theorem branch_same (U : Real M) (j n i : N M) (h : Agree r s m) :
    branchCost U j n m r i = branchCost U j n m s i := by
  have d : Window U j n m r = Window U j n m s := by
    funext y
    apply propext
    exact ⟨fun t => ⟨fun k l => (h k l).symm.trans (t.1 k l),t.2⟩,
      fun t => ⟨fun k l => (h k l).trans (t.1 k l),t.2⟩⟩
  rw [branchCost,branchCost,d]

/-- Exact conditional price identity for arbitrary replacement w. Both
branches use the actual entire oracle table after replacement, whereas
the prefix and the index can be evaluated before replacement. -/
theorem column_step (l : S m ≤ n) (q p : Op M) (B R r w : Real M) (j : N M) :
    let x := splice r w (S m)
    let T := readings (pull q) B x
    let a := selected (focus p) R x
    let b := selected (focus p) R r
    let z := bit w (indexAt p R (column r 0) m)
    plus (price T j n (S m) a) (branchCost T j n m b (if z = 0 then 1 else 0)) =
      plus (price T j n m a) (branchCost T j n m b z) := by
  have v := splice_other r w (Ne.symm (sn m))
  have h := prior_agree p R m v (fun i t => splice_other r w (ne_of_lt (ss.mpr t)))
  dsimp only
  rw [branch_selected,branch_split l,focus_selected,v,splice_same,
      branch_same _ _ _ _ h,branch_same _ _ _ _ h,branch_same _ _ _ _ h]
  have u : bit w (indexAt p R (column r 0) m) = 0 ∨
      bit w (indexAt p R (column r 0) m) = 1 := by unfold bit; split <;> simp
  rcases u with e|e
  · rw [e,ite_eq_left rfl,ev,add_assoc,add_assoc,comm (branchCost _ _ _ _ _ 0) (branchCost _ _ _ _ _ 1)]
  rw [e,ite_eq_right nz,ev,comm (plus _ _) (branchCost _ _ _ _ _ 0),add_assoc]

end RR.Internal.Consumer
