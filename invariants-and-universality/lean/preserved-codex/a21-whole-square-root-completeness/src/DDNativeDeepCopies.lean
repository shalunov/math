import DDNativeContiguous

noncomputable section
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel Decoration
open Descent.Shift.Paired.Native
open Equiv Function

variable (T : Trees) (e : Tolerances)

abbrev ChildSlot (n : Nat) :=
  Fin (angleAt T e n).q × Fin (Twist.blocks n (angleAt T e n).q) ×
    Fin (actual T e n).c.val × Fin (copies T e n - 1)

def CopyTrail (base : Nat) : Nat → Type
  | 0 => Unit
  | d+1 => ChildSlot T e (base+d) × CopyTrail base d

noncomputable instance (base d : Nat) : Fintype (CopyTrail T e base d) := by
  induction d with
  | zero => change Fintype Unit; infer_instance
  | succ d ih =>
    change Fintype (ChildSlot T e (base+d) × CopyTrail T e base d)
    letI := ih
    infer_instance

def throughTrail (base : Nat) : (d : Nat) → (j : Row T (base+d)) →
    CopyTrail T e base d → Σ k : Row T base, ContiguousCopy (twisted T e base k) (twisted T e (base+d) j)
  | 0,j,_ => ⟨j,⟨0,by simp,by simp⟩⟩
  | d+1,j,((m,b,z,v),tr) =>
    let k := fromSite T e (base+d) j (finProdFinEquiv (b,z))
    let u := throughTrail base d k tr
    ⟨u.1,u.2.trans (actual_word_copy T e j m b z v)⟩

theorem next_width_eq_parent (n : Nat) :
    (angleAt T e (n+1)).q =
      parentWidth n (angleAt T e n) (actual T e n).c.val (copies T e n) := by
  rw [next_q]
  unfold parentWidth
  change Twist.blocks n (angleAt T e n).q * (actual T e n).c.val * copies T e n *
    (angleAt T e n).q * (angleAt T e n).q = _
  ac_rfl

def trailIndex (base : Nat) : (d : Nat) →
    CopyTrail T e base d × Fin (angleAt T e base).q → Fin (angleAt T e (base+d)).q
  | 0,(_,t) => t
  | d+1,(((m,b,z,v),tr),t) =>
    let a := angleAt T e (base+d)
    let n := base+d
    let rho : Fin a.q → Fin (Twist.blocks n a.q) → Nat := fun m b => residue n a m.val b.val
    Fin.cast (next_width_eq_parent T e n).symm
      (copyAt rho (fun _ _ => Nat.le_of_lt (Nat.mod_lt _ a.pos))
        (m,b,z,v,trailIndex base d (tr,t)))

theorem trailIndex_injective (base d : Nat) : Injective (trailIndex T e base d) := by
  induction d with
  | zero =>
    rintro ⟨⟨⟩,t⟩ ⟨⟨⟩,u⟩ h
    exact Prod.ext rfl h
  | succ d ih =>
    rintro ⟨⟨⟨m,b,z,v⟩,tr⟩,t⟩ ⟨⟨⟨m',b',z',v'⟩,tr'⟩,t'⟩ h
    let a := angleAt T e (base+d)
    let rho : Fin a.q → Fin (Twist.blocks (base+d) a.q) → Nat :=
      fun m b => residue (base+d) a m.val b.val
    have hs (m b) : rho m b ≤ a.q := Nat.le_of_lt (Nat.mod_lt _ a.pos)
    have h' : copyAt rho hs (m,b,z,v,trailIndex T e base d (tr,t)) =
        copyAt rho hs (m',b',z',v',trailIndex T e base d (tr',t')) := by
      apply Fin.ext
      have hv := congrArg (fun x : Fin (angleAt T e (base+(d+1))).q => x.val) h
      exact hv
    have c := copyAt_injective rho hs h'
    have mEq := congrArg Prod.fst c
    have bEq := congrArg (fun p => p.2.1) c
    have zEq := congrArg (fun p => p.2.2.1) c
    have vEq := congrArg (fun p => p.2.2.2.1) c
    have tt := ih (congrArg (fun p => p.2.2.2.2) c)
    have trEq := congrArg Prod.fst tt
    have tEq := congrArg Prod.snd tt
    subst_vars
    rfl

theorem trailIndex_position (base d : Nat) (j : Row T (base+d))
    (tr : CopyTrail T e base d) (t : Fin (angleAt T e base).q) :
    (trailIndex T e base d (tr,t)).val = (throughTrail T e base d j tr).2.beginAt + t.val := by
  induction d with
  | zero => cases tr; simp [trailIndex,throughTrail]
  | succ d ih =>
    rcases tr with ⟨⟨m,b,z,v⟩,tr⟩
    let k := fromSite T e (base+d) j (finProdFinEquiv (b,z))
    have ht := ih k tr
    change cellBase (angleAt T e (base+d)).q (copies T e (base+d)) m b z +
      ((angleAt T e (base+d)).q - residue (base+d) (angleAt T e (base+d)) m.val b.val +
        v.val*(angleAt T e (base+d)).q + (trailIndex T e base d (tr,t)).val)
      = _
    rw [ht]
    change _ = ((actual_word_copy T e j m b z v).beginAt +
      (throughTrail T e base d k tr).2.beginAt) + t.val
    change _ = (cellBase _ _ m b z +
      ((angleAt T e (base+d)).q - residue (base+d) (angleAt T e (base+d)) m.val b.val +
        v.val*(angleAt T e (base+d)).q) + (throughTrail T e base d k tr).2.beginAt) + t.val
    simp only [Nat.add_assoc]
    rfl

theorem trail_read (base d : Nat) (j : Row T (base+d))
    (tr : CopyTrail T e base d) (t : Fin (angleAt T e base).q) :
    (twisted T e (base+d) j)[(trailIndex T e base d (tr,t)).val]? =
      (twisted T e base (throughTrail T e base d j tr).1)[t.val]? := by
  rw [trailIndex_position T e base d j tr t]
  exact (throughTrail T e base d j tr).2.readAt t.val
    (by rw [size_twisted]; exact t.isLt)

#print axioms trail_read
#print axioms trailIndex_injective
end ToralAbC.Nested.DualGauge
