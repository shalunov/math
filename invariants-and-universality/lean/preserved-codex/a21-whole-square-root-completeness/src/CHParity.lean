import CHWindow

/-! Summing the inherited low slots is the actual group parity.
The sparse coordinate selector is not used. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

variable {T : Trees} {n t : ℕ} {g : Branch.Vector}

theorem lo_shift (x : Vec (n+1)) (T : Trees) (g : Branch.Vector) :
    lo (x + sample T (n+1) g) = lo x + (fun i => g (label T i.val)) := by
  funext i
  rw [lo,lo,split_low]
  simp only [Pi.add_apply,split_low,sample,Fin.val_castLE,ite_eq_left (Nat.lt_succ_of_lt i.isLt)]

theorem key_shift (x : Vec (n+1)) (h : present T n t g) :
    key (x + sample T (n+1) g) = key x := by
  apply split_tail
  intro i hi
  simp [sample,unseen h hi]

theorem sign_shift (x : Vec (n+1)) (h : present T n t g) :
    sign (x + sample T (n+1) g) = sign x + parity g := by
  rw [sign,sign,lo_shift]
  simp only [Pi.add_apply,Finset.sum_add_distrib]
  apply congrArg
  let f : Fin n → List ℕ := fun i => label T i.val
  have hin : Injective f := by
    intro i j h₀
    have ht := (active_increasing T).injective (node_injective h₀)
    exact Fin.ext (Nat.succ.inj ht)
  have hs : g.support ⊆ Finset.univ.image f := by
    intro u hu
    obtain ⟨_,i,hi,he⟩ := (observed_at T n t _).mp (h hu)
    exact Finset.mem_image.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,he⟩
  rw [parity,Finsupp.sum_of_support_subset g hs _ (fun _ _ => rfl),Finset.sum_image hin.injOn]

theorem split_shift (x : Vec n) (T : Trees) (g : Branch.Vector) :
    split (prior n) (x + sample T n g) =
    ((split (prior n) x).1 + (fun i => g (label T i.val)),(split (prior n) x).2) := by
  apply Prod.ext
  · funext i
    rw [split_low]
    simp only [Pi.add_apply,split_low,sample,Fin.val_castLE,ite_eq_left i.isLt]
  · exact split_tail _ _ _ (fun i hi => by simp [sample,not_lt.mpr hi])

namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)

theorem tuple_rev (c : B.Cell) : B.tupleAt c.rev = B.tupleAt c := by
  obtain ⟨⟨d,h,v,x,y⟩,rfl⟩ := B.address.surjective c
  have e : (B.address (d,h,v,x,y)).rev = B.address (d.rev,h.rev,v.rev,x.rev,y.rev) := by
    change (finProdFinEquiv (d,finProdFinEquiv (h,
      finProdFinEquiv (v,finProdFinEquiv (x,y))))).rev = _
    erw [rev_pair,rev_pair,rev_pair,rev_pair]
    rfl
  rw [e,tupleAt,tupleAt,symm_apply_apply,symm_apply_apply]
  exact B.F.rev_base _ _ _ _

theorem tuple_toggle (c : B.Cell) (b : ZMod 2) :
    B.tupleAt (toggle b c) = B.tupleAt c := by
  rcases binary b with rfl|rfl
  · rw [toggle_zero]
  · rw [toggle_one,B.tuple_rev]

end Bank

end ToralAbC.Nested.Channel
