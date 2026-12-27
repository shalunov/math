import TransImage824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

open Classical
structure router (p q r : Program M) (m : M.obj) : Prop where
  left : program p
  right : program q
  ready : program r
  bound : nat M m
  positive : M.mem M.empty m
  regs : ∀ j, M.mem j q.len → M.mem (M.app q.reg j) m
  instructions : ∀ s, s < 8 → ∀ i, M.mem i p.len → ∀ j, M.mem j (M.succ m) ∨ M.mem j q.len →
    line r (tagPc h s i j) (atMode h p q r.len m s i j)

variable {p q r : Program M} {m i j : M.obj}
include h
theorem router_exists (a : program p) (b : program q) :
    ∃ r m, router h p q r m := by
  obtain ⟨k,nk,v⟩ := uniform h q.reg M.omega _ b.1
  let m := M.succ k
  have nm : nat M m := h.succ_nat nk
  obtain ⟨c,nc,l,w⟩ := enlarge h (h.succ_nat nm) b.1
  obtain ⟨K,d⟩ := capacity_exists h a.1 nc
  obtain ⟨r,t,e,u⟩ := assemble_modes h a b d.1 nm
  refine ⟨r,m,a,b,t,nm,h.zero_le nk,?_,?_⟩
  · intro j e'
    have s := b.2.2.1.2 j e'
    obtain ⟨x,g,f,_⟩ := v _ e' ⟨_,s.1,s.2,s.1⟩
    rw [(h.fmap b.2.2.1 f).2]
    exact (h.succ_iff ..).mpr (.inr g)
  intro s sl i il j jl
  have jc := jl.elim (fun x => Address.lt_trans h nc x l) (fun x => Address.lt_trans h nc x w)
  rw [e]
  exact u s sl i j (h.lt_nat a.1 il) (h.lt_nat nc jc) (d.2 s sl i j il jc)

theorem route_fixed (v : router h p q r m) (il : M.mem i p.len)
    (s : Nat) (sl : s < 8) :
    line r (tagPc h s i M.empty) (atMode h p q r.len m s i M.empty) :=
  v.instructions s sl i il _ (.inl (h.zero_le v.bound))

theorem route_end (v : router h p q r m) (il : M.mem i p.len) :
    line r (tagPc h 1 i m) (atMode h p q r.len m 1 i m) :=
  v.instructions 1 (by decide) i il _ (.inl ((h.succ_iff ..).mpr (.inl rfl)))

theorem main_term (v : router h p q r m) : termMap M (mainPC h p r.len) :=
  tm_main h p v.ready.1 (tm_id h)

theorem sub_term (i : M.obj) (ni : nat M i) (q : Program M) : termMap M (subPC h q i) :=
  tm_sub h q (tm_const h ni) (tm_id h)

theorem out_inj (ni : nat M i) (nj : nat M j) (e : outReg h i = outReg h j) : i = j :=
  (pc_inj h h.zero_nat ni h.zero_nat nj e).2
theorem in_inj (ni : nat M i) (nj : nat M j) (e : inReg h i = inReg h j) : i = j :=
  (pc_inj h (h.succ_nat h.zero_nat) ni (h.succ_nat h.zero_nat) nj e).2
theorem bank_ne (ni : nat M i) (nj : nat M j) : outReg h i ≠ inReg h j :=
  fun e => h.zero_ne_one (pc_inj h h.zero_nat ni (h.succ_nat h.zero_nat) nj e).1
theorem tmp_out (ni : nat M i) : outReg h i ≠ scratchReg h :=
  fun e => Nat.zero_ne_add_one _ (number_inj h (i := 0) (j := 2)
    (pc_inj h h.zero_nat ni (number_nat h 2) h.zero_nat e).1)
theorem tmp_in (ni : nat M i) : inReg h i ≠ scratchReg h :=
  fun e => (by decide : 1 ≠ 2) (number_inj h (i := 1) (j := 2)
    (pc_inj h (number_nat h 1) ni (number_nat h 2) h.zero_nat e).1)
end Brief824.Degree
