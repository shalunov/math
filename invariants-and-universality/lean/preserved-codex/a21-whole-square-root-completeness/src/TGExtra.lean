import CHHierarchy

/-! An extra signed translation of the separated bank if visibility
is dropped. This is an obstruction to using finite skew alone to infer
membership in a prescribed group. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.TraceGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel

variable (T : Trees)
def extra := Finsupp.single (label T 0) (1:ZMod 2)

theorem extra_parity : parity (extra T) = 1 := by
  simp [parity,extra]

theorem extra_fixed (t : ℕ) : rho t (extra T) = extra T := by
  have ht : (label T 0).length ≤ t+1 := (first_length T).le.trans (Nat.succ_pos t)
  rw [extra,rho_single,List.take_of_length_le ht]

theorem extra_visible {n : ℕ} (hn : 0 < n) : present T n 0 (extra T) := by
  intro u hu
  have he : u = label T 0 := by simpa [extra] using hu
  subst u
  exact (observed_at T n 0 _).mpr ⟨first_length T,0,hn,rfl⟩

theorem extra_missing (n t : ℕ) : ¬ present T n (t+1) (extra T) := by
  intro h
  have hu : label T 0 ∈ (extra T).support := by simp [extra]
  have ht := ((observed_at T n (t+1) _).mp (h hu)).1
  have hh : (label T 0).length = 1 := first_length T
  omega

theorem extra_compatible : Compatible T (fun _ => extra T) := by
  intro d t hd
  apply Eventually.of_forall
  intro n ht q
  rw [predecessor,extra_fixed]

variable {n t : ℕ} {a : Angle} {s : Pos}
theorem extra_bank (B : Channel.Bank n a s) (hn : 0 < n) (ht : t+1 ≤ B.F.r)
    (j k : B.Out)
    (he : trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) k =
      act T (n+1) (t+1) (extra T) (trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) j))
    (p : B.Col) :
    trim (ht.trans (Nat.le_succ B.F.r)) (B.F.oldCode (B.emit k p)) =
      act T n (t+1) (extra T) (trim (ht.trans (Nat.le_succ B.F.r))
        (B.F.oldCode (B.emit j p.rev))) := by
  obtain ⟨⟨c,z⟩,rfl⟩ := finProdFinEquiv.surjective p
  erw [rev_pair,B.at_cell,B.at_cell,Channel.Bank.atom,Channel.Bank.atom,
    apply_symm_apply,apply_symm_apply]
  funext i
  let u : B.Ix := i.castLE (ht.trans (Nat.le_succ B.F.r))
  have hi : u.val < B.F.r := i.isLt.trans_le ht
  have hh : B.select k c u = B.select j (toggle (parity (extra T)) c) u +
      sample T (n+1) (extra T) := by
    rw [B.selected_inherited _ _ _ hi,B.selected_inherited _ _ _ hi,← extra_fixed T i.val]
    exact congrFun he i
  have h := B.skew_digit (extra_visible T hn) j k c u hi hh z
  rw [extra_parity,toggle_one,toggle_one] at h
  change B.digit k c u z = B.digit j c.rev u z.rev + sample T n (rho i.val (extra T))
  rw [extra_fixed]
  exact h

end ToralAbC.Nested.TraceGauge
