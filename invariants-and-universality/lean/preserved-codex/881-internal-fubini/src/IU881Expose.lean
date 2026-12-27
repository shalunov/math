import IU881OneInput
/-! Expose the actual dependent tape. The complementary random tape
may retain unused bits, including all positions of the overwritten row. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

def selectBits (q : Fn M) (x : Real M) := tape (fun i => bit x (q i))

theorem selectV {q : Fn M} (hq : Inside q) (v : RV A r) :
    RV A (fun t => selectBits q (r t)) :=
  FnV.tape (v.bit.up.call ((FnV.fixed hq).call (Num.norm (V.last _))))

theorem select_bit {q : Fn M} (hq : Inside q) (x : Real M) (i : N M) :
    bit (selectBits q x) i = bit x (q i) := by
  have v : FnV (base M) (fun _ i => bit x (q i)) :=
    (RV.const x).bit.call ((FnV.fixed hq).call (Num.norm (V.last _)))
  exact ((v.internal M.empty).bit_tape i).trans (bit_bool x _)

theorem select_fair {q : Fn M} (hq : Inside q) (inj : ∀ i j, q i = q j → i = j)
    (p : Real M → Prop) :
    Fair M (fun z => p (selectBits q z)) ↔ Fair M p := by
  let r := fun i j => i = q j
  have d : D (base M).up.up (fun a => r (asN M a.1.2) (asN M a.2)) :=
    (Num.norm (V.last _).up).eq ((FnV.fixed hq).call (Num.norm (V.last _)))
  have u : partialBij M (wiring M r) := by
    unfold partialBij; simp only [wiring_edge d,r]
    exact ⟨fun _ _ _ a b => inj _ _ (a.symm.trans b),fun _ _ _ a b => a.trans b.symm⟩
  apply fair_transport u
  intro x y e
  have t : selectBits q x = y := by
    apply Real.by_bit; intro i
    rw [select_bit hq]; unfold bit
    rw [e _ _ ((wiring_edge d (q i) i).mpr rfl)]
  rw [t]

def frontTape (x : Real M) := selectBits ev x
def backTape (x : Real M) := selectBits (fun i => S (ev i)) x

theorem ev_in (M : Model.{u}) : Inside (ev (M:=M)) :=
  graph_exists (by unfold ev; fd)

theorem odd_in (M : Model.{u}) : Inside (fun i : N M => S (ev i)) :=
  graph_exists (by unfold ev; fd)

theorem front_join (x y : Real M) : frontTape (join x y) = x :=
  Real.by_bit fun i => (select_bit (ev_in M) _ i).trans (join_spec x y i).1

theorem back_join (x y : Real M) : backTape (join x y) = y :=
  Real.by_bit fun i => (select_bit (odd_in M) _ i).trans (join_spec x y i).2

theorem join_tapes (x : Real M) : join (frontTape x) (backTape x) = x := by
  apply Real.by_bit; intro k
  rcases parity k with ⟨i,rfl|rfl⟩
  · exact (join_spec _ _ i).1.trans (select_bit (ev_in M) _ _)
  · exact (join_spec _ _ i).2.trans (select_bit (odd_in M) _ _)

def resample (n k : N M) :=
  if k = cp n (hi k) then S (ev (hi k)) else ev k

theorem resample_in (n : N M) : Inside (resample n) :=
  graph_exists (by unfold resample ev; fd)

theorem ev_inj {i j : N M} (e : ev i = ev j) : i=j := by
  have h := congrArg div2 e
  rw [div_even,div_even] at h
  exact (cp_inj h).1

theorem odd_inj {i j : N M} (e : S (ev i) = S (ev j)) : i=j := by
  have h := congrArg div2 e
  rw [div_odd,div_odd] at h
  exact (cp_inj h).1

theorem ev_ne_odd (i j : N M) : ev i ≠ S (ev j) := by
  intro e
  have h := congrArg div2 e
  rw [div_even,div_odd] at h
  exact nz (cp_inj h).2.symm

theorem resample_inj (n i j : N M) (e : resample n i = resample n j) : i = j := by
  unfold resample at e
  split at e <;> rename_i a <;> split at e <;> rename_i b
  · exact a.trans ((congrArg (cp n) (odd_inj e)).trans b.symm)
  · exact (ev_ne_odd _ _ e.symm).elim
  · exact (ev_ne_odd _ _ e).elim
  · exact ev_inj e

def splice (n : N M) (x y : Real M) := selectBits (resample n) (join x y)

theorem spliceV (n : N M) (a : RV A r) (b : RV A s) :
    RV A (fun t => splice n (r t) (s t)) :=
  selectV (resample_in n) (joinV a b)

theorem splice_row (n : N M) (x y : Real M) : row M (splice n x y) n = y := by
  apply Real.by_bit; intro k
  have t : bit (row M (splice n x y) n) k = bit (splice n x y) (cp n k) := by
    unfold bit; rw [row_spec]
  rw [t,splice,select_bit (resample_in n),resample,hi_cp,ite_eq_left rfl]
  exact (join_spec x y k).2

theorem splice_other (h : m ≠ n) (x y : Real M) :
    row M (splice n x y) m = row M x m := by
  apply Real.by_bit; intro k
  have t (z : Real M) : bit (row M z m) k = bit z (cp m k) := by
    unfold bit; rw [row_spec]
  rw [t,t,splice,select_bit (resample_in n),resample,hi_cp,
      ite_eq_right (fun e => h (cp_inj e).1)]
  exact (join_spec x y _).1

def joint (p : Real M → Real M → Prop) :=
  Fair M (fun z => p (frontTape z) (backTape z))

theorem splice_law (n : N M) (p : Real M → Prop) :
    joint (fun x y => p (splice n x y)) ↔ Fair M p := by
  unfold joint splice
  simp only [join_tapes]
  exact select_fair (resample_in n) (resample_inj _) p

end IU881.Freeze
