import HeadOpenCodes

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}

def allBans (M : U) (s : HistFn) (b : ℕ) : Set Tape :=
  {x | ∃ n : ℕ, ∃ r t : R M, banned (exponent b n) (replyAt s (twin r.val t.val) n) x}

theorem allBans_open (M : U) (s : HistFn) (b : ℕ) : IsOpen (allBans M s b) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨n,r,t,h⟩
  exact ⟨_,fun _ hy => ⟨n,r,t,hy⟩,
    (clopen_ban (exponent b n) (replyAt s (twin r.val t.val) n)).2,h⟩

theorem ban_ext {x y : Tape} {d w : ℕ} (h : banned d w x)
    (he : ∀ j < d + w.unpair.1, y j = x j) : banned d w y := by
  obtain ⟨j,hj,flag,bits⟩ := h
  exact ⟨j,hj,flag,fun i hi => (he i hi).trans (bits i hi)⟩

theorem allBans_code (Z : TransitiveZF M) {s : HistFn} (hs : seqCode s ∈ M) (b : ℕ) :
    OpenTape Z (allBans M s b) := by
  let p := fun (k : ℕ) (x : R M) => ∃ n : ℕ, ∃ r t : R M,
    exponent b n + (replyAt s (twin r.val t.val) n).unpair.1 < k ∧
    banned (exponent b n) (replyAt s (twin r.val t.val) n) x.val
  apply openTape_of_tests Z _ p
  · let B := Box.real Z
    let T := (N Z).prod B
    let P := T.prod (N Z)
    have k : Num (((T.prod (N Z)).prod B).prod B) (fun u => u.1.1.1.1) := (((V.fst (N Z) B).up (N Z)).up B).up B
    have x := (((V.snd (N Z) B).up (N Z)).up B).up B
    have n := ((Num.last T).up B).up B
    have d := (Num.const b).add ((Num.const 3).mul n.succ)
    have w := codedReply hs (u:=fun u : (((ℕ × R M) × ℕ) × R M) × R M =>
      twin u.1.2.val u.2.val) (codeTwin ((V.snd P B).up B) (V.snd (P.prod B) B)) n
    have test := codeBan (z:=fun u : (((ℕ × R M) × ℕ) × R M) × R M => u.1.1.1.2) d w x
    have width := (d.add w.left).lt k
    exact D.some (N Z) (D.some B (D.some B (width.and test)))
  · rintro k x ⟨n,r,t,hk,h⟩ y hy
    exact ⟨n,r,t,ban_ext h fun i hi => hy _ (hi.trans hk)⟩
  · rintro x ⟨n,r,t,h⟩
    let k := exponent b n + (replyAt s (twin r.val t.val) n).unpair.1
    exact ⟨k+1,Nat.succ_pos _,fun y hy =>
      ⟨n,r,t,Nat.lt_succ_self _,ban_ext h fun i hi => (hy _ (Nat.lt_succ_of_lt hi)).symm⟩⟩

/-- At round n each one of the four paired digits matters, and there
are n+1 such digits. No count of the reals of M occurs in this bound. -/
theorem allBans_bound (M : U) (s : HistFn) (b : ℕ) :
    fairHaar (allBans M s b) ≤ ((2 : ℝ≥0∞)^b)⁻¹ := by
  let W := fun n : ℕ => Fin (n+1) → Fin 4
  let back := fun (n : ℕ) (w : W n) (j : ℕ) => if h : j < n+1 then (w ⟨j,h⟩).val else 0
  let C := fun (n : ℕ) (w : W n) => {x | banned (exponent b n) (replyAt s (back n w) n) x}
  have sub : allBans M s b ⊆ ⋃ n, ⋃ w, C n w := by
    rintro x ⟨n,r,t,h⟩
    let w : W n := fun j => ⟨twin r.val t.val j.val,twin_lt _ _ _⟩
    have eq := reply_prefix s (back n w) (twin r.val t.val) n
      (fun j hj => by simp only [back,dite_eq_left (Nat.lt_succ_of_le hj),w])
    refine mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨w,?_⟩⟩
    unfold C
    rwa [eq]
  refine le_trans (measure_mono sub) ((measure_iUnion_le _).trans ?_)
  rw [← budget_sum b]
  apply ENNReal.tsum_le_tsum
  intro n
  refine le_trans (measure_iUnion_le _) ?_
  calc
    _ ≤ ∑' _ : W n, ((2 : ℝ≥0∞)^(exponent b n))⁻¹ :=
      ENNReal.tsum_le_tsum fun _ => ban_cost _ _
    _ = _ := by
      simp only [W,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

end InternalRHead
