import DGNative

/-! A local condition on the observable old letters. Read the high digits
in reverse. Above a fixed finite cutoff the low tracks on the last digit
agree too. The cutoff need only hold on one column. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
variable (T : Trees) (e : Tolerances) {n t : ℕ}

def track (ht : t+1 ≤ Variable.rank T n) (j : Row T (n+1)) (z : Slot T e n) : Low n :=
  let w := cut (bits T) (n+1)
  let value := (bank T e n).F.oldCode (recoded T e n j w z) ⟨t,ht.trans (Nat.le_succ _)⟩
  fun i => value (i.castLE (room n).le)

def quiet (ht : t+1 ≤ Variable.rank T n) (j k : Row T (n+1)) (N : ℕ) :=
  ∃ z : Slot T e n, ∀ i : Fin n, N ≤ i.val → track T e ht k z i = track T e ht j z.rev i

def responds (ht : t+1 ≤ Variable.rank T n) (j k : Row T (n+1)) (g : Branch.Vector) :=
  π T (ht.trans (inc T n)) k =
    move T (ht.trans (inc T n)) g (π T (ht.trans (inc T n)) j)

theorem track_eq (ht : t+1 ≤ Variable.rank T n) (j k : Row T (n+1))
    {g : Branch.Vector} (hg : present T n t g) (hp : parity g = 1)
    (he : responds T ht j k g) (z : Slot T e n) (i : Fin n) :
    track T e ht k z i = track T e ht j z.rev i + g (label T i.val) := by
  have hh := congrArg (expose T (ht.trans (inc T n))) he
  rw [expose_row,move_view,expose_row] at hh
  have hs := signed_skew T (bank T e n) (t:=t) ht hg (code T (n+1) j) (code T (n+1) k) hh z
  rw [hp,toggle_one] at hs
  have hv := congrFun (congrFun hs (Fin.last t)) (i.castLE (room n).le)
  change _ = _ + sample T n (rho t g) (i.castLE (room n).le) at hv
  rw [rho_same hg,sample,ite_eq_left (show (i.castLE (room n).le).val < n from i.isLt)] at hv
  simp only [track,recoded_eq]
  exact hv

theorem quiet_iff (ht : t+1 ≤ Variable.rank T n) (j k : Row T (n+1))
    {g : Branch.Vector} (hg : present T n t g) (hp : parity g = 1)
    (he : responds T ht j k g) (N : ℕ) :
    quiet T e ht j k N ↔ present T N t g := by
  constructor
  · rintro ⟨z,hz⟩ u hu
    obtain ⟨hl,i,hi,rfl⟩ := (observed_at T n t u).mp (hg hu)
    refine (observed_at T N t _).mpr ⟨hl,i,?_,rfl⟩
    by_contra! h
    have h₁ := hz ⟨i,hi⟩ h
    rw [track_eq T e ht j k hg hp he] at h₁
    exact Finsupp.mem_support_iff.mp hu (add_left_cancel (h₁.trans (add_zero _).symm))
  · intro h
    refine ⟨⟨0,Nat.mul_pos (bank T e n).cells_pos (bank T e n).Lpos⟩,?_⟩
    intro i hi
    rw [track_eq T e ht j k hg hp he,unseen h hi,add_zero]

theorem recoded_readable (n : ℕ) (w : Word Bits (n+1)) :
    Readable (fun j => recoded T e n j w) := by
  intro j k u m hu hend hm he
  apply sync T (bank T e n) (code T (n+1) j) (code T (n+1) k) u m hu hend hm
  intro i hi hx hy
  simpa only [recoded_eq] using he i hi hx hy

end ToralAbC.Nested.DualGauge
