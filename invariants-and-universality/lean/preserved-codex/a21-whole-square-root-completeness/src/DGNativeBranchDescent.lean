import DGNativeMirrorCoordinate
import DGBranch
namespace ToralAbC.Nested.DualGauge
open Equiv
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel TraceGauge Decoration

private theorem prod_rev {M C : Nat} (d : Fin M) (u : Fin C) :
    finProdFinEquiv (d.rev,u.rev) = (finProdFinEquiv (d,u)).rev := by
  apply Fin.ext
  change u.rev.val+C*d.rev.val = (finProdFinEquiv (d,u)).rev.val
  rw [Fin.val_rev (finProdFinEquiv (d,u))]
  change u.rev.val+C*d.rev.val = M*C-(u.val+C*d.val+1)
  have hD : d.rev.val+d.val+1=M := by rw [Fin.val_rev]; have h := d.isLt; omega
  have hU : u.rev.val+u.val+1=C := by rw [Fin.val_rev]; have h := u.isLt; omega
  have he := congrArg (C*·) hD
  simp only [Nat.mul_add,Nat.mul_one] at he
  rw [Nat.mul_comm M C]
  omega

theorem reflected_child_action (T : Trees) (e : Tolerances) {n t : Nat}
    (ht : t+1 ≤ Variable.rank T n) (j k : Row T (n+1))
    {g : Branch.Vector} (hg : present T n t g) (hp : parity g = 1)
    (he : responds T ht j k g)
    (d : Fin (Twist.blocks n (angleAt T e n).q))
    (u : Fin (actual T e n).c.val) :
    π T ht (fromSite T e n k (finProdFinEquiv (d.rev,u.rev))) =
      move T ht g (π T ht (fromSite T e n j (finProdFinEquiv (d,u)))) := by
  let eC := finCongr (actual T e n).columns
  have hI : eC (finProdFinEquiv (d.rev,u.rev)) = (eC (finProdFinEquiv (d,u))).rev := by
    rw [prod_rev]
    apply Fin.ext
    simp only [eC,finCongr_apply,Fin.val_cast,Fin.val_rev]
    exact congrArg (fun N => N-((finProdFinEquiv (d,u)).val+1)) (actual T e n).columns
  change π T ht (older T e n k (eC (finProdFinEquiv (d.rev,u.rev)))) = _
  rw [hI]
  have hh := skew_read T e ht j k hg he ((eC (finProdFinEquiv (d,u))).rev)
  rw [hp,toggle_one,Fin.rev_rev] at hh
  exact hh
theorem reflected_frame_address {Q K C F : Nat}
    (m : Fin Q) (d : Fin K) (u : Fin C) (i : Fin F) :
    let x := finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (m,d),u),i)
    let y := finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (m.rev,d.rev),u.rev),i.rev)
    y = x.rev := by
  dsimp only
  repeat rw [prod_rev]

theorem branch_reflected_child_at_origin (T : Trees) (e : Tolerances) {n t : Nat}
    (ht : t+1 ≤ Variable.rank T n) (j k : Row T (n+1))
    {g : Branch.Vector} (hg : present T n t g) (hp : parity g = 1) (he : responds T ht j k g)
    (m : Fin (angleAt T e n).q)
    (d : Fin (Twist.blocks n (angleAt T e n).q))
    (u : Fin (actual T e n).c.val)
    (i : Fin (copies T e n*(angleAt T e n).q)) :
    let a := angleAt T e n
    let l := copies T e n
    let r := residue n a m.val d.val
    let s := residue n a m.rev.val d.rev.val
    let b := i.val-(a.q-r)
    a.q-r ≤ i.val → b < (l-1)*a.q → (r ≠ 0 ∨ i.val < (l-1)*a.q) →
    a.q-s ≤ i.rev.val ∧ i.rev.val-(a.q-s) < (l-1)*a.q ∧
    (i.rev.val-(a.q-s))%a.q = a.q-1-b%a.q ∧
    π T ht (fromSite T e n k (finProdFinEquiv (d.rev,u.rev))) =
      move T ht g (π T ht (fromSite T e n j (finProdFinEquiv (d,u)))) := by
  dsimp only
  intro h₁ h₂ h₃
  have hx := actual_mirrored_payload_coordinate n (angleAt T e n) (copies T e n)
    m.val d.val i.val (at_least_two T e n) m.isLt d.isLt h₁ h₂ h₃
  simp only [Fin.val_rev]
  have hI : copies T e n * (angleAt T e n).q - (i.val+1) =
      copies T e n * (angleAt T e n).q - 1-i.val := by omega
  rw [hI,show (angleAt T e n).q-(m.val+1)=(angleAt T e n).q-1-m.val by omega,
    show Twist.blocks n (angleAt T e n).q-(d.val+1)=Twist.blocks n (angleAt T e n).q-1-d.val by omega]
  exact ⟨hx.1,hx.2.1,hx.2.2,reflected_child_action T e ht j k hg hp he d u⟩
end ToralAbC.Nested.DualGauge
