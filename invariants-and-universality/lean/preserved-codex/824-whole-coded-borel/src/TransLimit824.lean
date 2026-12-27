import TransPair824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

open Classical
variable {a b i k j : M.obj}

include h
theorem tm_bound {f} (v : termMap M f) (na : nat M a) :
    ∃ m, nat M m ∧ ∀ i, M.mem i a → M.mem (f i) m := by
  obtain ⟨F,t,e⟩ := v
  obtain ⟨m,n,r⟩ := uniform h F M.omega a na
  refine ⟨m,n,?_⟩
  intro i ia
  have ni := h.lt_nat na ia
  obtain ⟨y,w,z,_⟩ := r _ ia ⟨_,(t.2 i ni).1,(t.2 i ni).2,(t.2 i ni).1⟩
  rw [← e i ni,(h.fmap t z).2]
  exact w

theorem pair_bound (na : nat M a) (nb : nat M b) :
    ∃ m, nat M m ∧ ∀ i j, M.mem i a → M.mem j b → M.mem (pc2 h i j) m := by
  let P := fun i j : O M => ∀ k, M.mem k b → M.mem (pc2 h i.val k) j.val
  have d : RelIn M P := by
    refine rel_by h P (.all (.imp (.mem 0 4)
      (someQ (both (Syntax.index 6 3 1 0) (.mem 0 2))))) (push b fun _ => M.omega) ?_
    intro i j t
    rw [all_ok]
    apply forall_congr'
    intro k
    rw [imp_ok,mem_ok]
    apply imp_congr_right
    intro kb
    change M.mem k b at kb
    have v := pc_idx h i.property (h.lt_nat nb kb)
    rw [some_ok]
    constructor
    · rintro ⟨y,e⟩
      rw [both_ok,index_ok h _ _ _ _ _ rfl,mem_ok] at e
      rw [Address.index_unique h v e.1]
      exact e.2
    · exact fun e => ⟨_,(both_ok ..).mpr ⟨(index_ok h _ _ _ _ _ rfl).mpr v,e⟩⟩
  obtain ⟨E,t⟩ := d
  obtain ⟨m,n,r⟩ := uniform h E M.omega a na
  refine ⟨m,n,?_⟩
  intro i j ia jb
  have ni := h.lt_nat na ia
  obtain ⟨l,nl,v⟩ := tm_bound h (tm_pc h (tm_const h ni) (tm_id h)) nb
  obtain ⟨x,w,z,nx⟩ := r _ ia ⟨l,nl,(t ⟨_,ni⟩ ⟨_,nl⟩).mpr v,nl⟩
  exact Address.lt_trans h n ((t ⟨_,ni⟩ ⟨_,nx⟩).mp z j jb) w

noncomputable def tagPc (s : Nat) (i j : M.obj) := pc2 h (pc2 h i j) (number M s)
noncomputable def outReg (i : M.obj) := pc2 h M.empty i
noncomputable def inReg (i : M.obj) := pc2 h M.one i
noncomputable def scratchReg := pc2 h M.two M.empty

theorem tagNat (s : Nat) (i j : M.obj) : nat M (tagPc h s i j) := pc_nat h .. 
theorem reg_out : termMap M (outReg h) := tm_pc h (tm_const h h.zero_nat) (tm_id h)
theorem reg_in : termMap M (inReg h) := tm_pc h (tm_const h (h.succ_nat h.zero_nat)) (tm_id h)
theorem tagMap (s : Nat) {f g} (u : termMap M f) (v : termMap M g) :
    termMap M (fun i => tagPc h s (f i) (g i)) :=
  tm_pc h (tm_pc h u v) (tm_const h (number_nat h s))

def capacity (a b K : M.obj) := nat M K ∧ ∀ s, s < 8 → ∀ i j,
  M.mem i a → M.mem j b → M.mem (tagPc h s i j) K

theorem capacity_exists (na : nat M a) (nb : nat M b) : ∃ K, capacity h a b K := by
  obtain ⟨m,n,r⟩ := pair_bound h na nb
  obtain ⟨K,t,v⟩ := pair_bound h n (number_nat h 8)
  obtain ⟨_,_,u⟩ := fixed_table h id 8
  exact ⟨K,t,fun s e i j ia jb => v _ _ (r i j ia jb) (u s e).1⟩
end Brief824.Degree
