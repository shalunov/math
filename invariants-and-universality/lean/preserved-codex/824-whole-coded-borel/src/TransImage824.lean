import TransLayout824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

open Classical
variable {p q : Program M} {K m : M.obj}
noncomputable def atMode (p q : Program M) (K m : M.obj) (t : Nat) (i j : M.obj) : Ins M :=
  let F := fun X => fetchNat M p.len X i
  let S := fun X => fetchNat M q.len X j
  let dst := outReg h (F p.reg)
  let bot := inReg h M.empty
  let J := fun a => tagPc h a i M.empty
  match t with
  | 0 => if M.mem (F p.op) M.two then
       ⟨F p.op,dst,mainPC h p K (F p.yes),mainPC h p K (F p.no)⟩
    else ⟨M.one,scratchReg h,J 1,J 0⟩
  | 1 => if M.mem j m then ⟨M.one,inReg h j,tagPc h 1 i (M.succ j),tagPc h 1 i j⟩
    else ⟨M.one,dst,J 4,J 2⟩
  | 2 => ⟨M.empty,bot,J 3,J 3⟩
  | 3 => ⟨M.empty,scratchReg h,tagPc h 1 i m,tagPc h 1 i m⟩
  | 4 => ⟨M.one,scratchReg h,subPC h q i M.empty,J 5⟩
  | 5 => ⟨M.empty,dst,J 4,J 4⟩
  | 6 => ⟨S q.op,inReg h (S q.reg),subPC h q i (S q.yes),subPC h q i (S q.no)⟩
  | _ => ⟨M.one,bot,mainPC h p K (F p.no),mainPC h p K (F p.yes)⟩

include h
theorem tm_mode (a : program p) (b : program q) (nk : nat M K) (nm : nat M m)
    {f g} (u : termMap M f) (v : termMap M g) :
    ∀ s : Nat, tmIns M (fun x => atMode h p q K m s (f x) (g x)) := by
  have z := tm_const h h.zero_nat
  have o := tm_const h (show nat M M.one from h.succ_nat h.zero_nat)
  have e := tm_const h (pc_nat h M.two M.empty)
  have l := tm_pc h z (tm_fetch h u a.2.2.1)
  have t := tm_pc h o z
  have j (s) := tagMap h s u z
  have s := tm_main h p nk (tm_fetch h u a.2.2.2.1)
  have d := tm_main h p nk (tm_fetch h u a.2.2.2.2)
  intro k
  match k with
  | 0 => exact tm_choose h (tm_fetch h u a.2.1) M.two
           (tm_mk (tm_fetch h u a.2.1) l s d) (tm_mk o e (j 1) (j 0))
  | 1 => exact tm_choose h v m
           (tm_mk o (tm_pc h o v) (tagMap h 1 u (tm_succ h v)) (tagMap h 1 u v))
           (tm_mk o l (j 4) (j 2))
  | 2 => exact tm_mk z t (j 3) (j 3)
  | 3 => exact tm_mk z e (tagMap h 1 u (tm_const h nm)) (tagMap h 1 u (tm_const h nm))
  | 4 => exact tm_mk o e (tm_sub h q u z) (j 5)
  | 5 => exact tm_mk z l (j 4) (j 4)
  | 6 => exact tm_mk (tm_fetch h v b.2.1) (tm_pc h o (tm_fetch h v b.2.2.1))
           (tm_sub h q u (tm_fetch h v b.2.2.2.1)) (tm_sub h q u (tm_fetch h v b.2.2.2.2))
  | _+7 => exact tm_mk o t d s

noncomputable def modeList (M : Sets.{u}) (t : M.obj) (s : Nat → Ins M) : Nat → Ins M
  | 0 => s 0
  | k+1 => if t = number M k then s k else modeList M t s k

theorem mode_hit (t k : Nat) (s : Nat → Ins M) (u : t < k) :
    modeList M (number M t) s k = s t := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ u)
  | succ k ih =>
    rw [modeList]
    split
    · rename_i e
      rw [number_inj h e]
    · rename_i e
      exact ih (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u) fun w => e (congrArg _ w))

theorem assemble_modes (a : program p) (b : program q) (nk : nat M K) (nm : nat M m) :
    ∃ r, program r ∧ r.len = K ∧ ∀ s, s < 8 → ∀ i j, nat M i → nat M j →
      M.mem (tagPc h s i j) K → line r (tagPc h s i j) (atMode h p q K m s i j) := by
  let L := fun x k => modeList M (projN h false x) (fun s => atMode h p q K m s
    (projN h true (projN h true x)) (projN h false (projN h true x))) k
  have v (k : Nat) : tmIns M (fun i => L i k) := by
    have u := tm_proj h (tm_id h) true
    have w := tm_mode h a b nk nm (tm_proj h u true) (tm_proj h u false)
    induction k with
    | zero => exact w 0
    | succ k ih => exact tm_case h (tm_proj h (tm_id h) false) (number M k) (w k) ih
  obtain ⟨r,t,e,l⟩ := tm_assemble h nk (v 8)
  refine ⟨r,t,e,?_⟩
  intro s u i j ni nj k
  have d := l _ k
  simp only [L,tagPc,proj_eq h false (pc_nat h i j) (number_nat h s),
    proj_eq h true (pc_nat h i j) (number_nat h s),Bool.false_eq_true,ite_false,ite_true,
    proj_eq h true ni nj,proj_eq h false ni nj,mode_hit h _ _ _ u] at d
  exact d
end Brief824.Degree
