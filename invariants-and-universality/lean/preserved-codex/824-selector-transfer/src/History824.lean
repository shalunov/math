import Alternation824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

/-- The least word coding the given internal finite history. -/
def hist (M : Sets.{u}) (W x n k : M.obj) :=
  Run.pattern M W n k x ∧ ∀ l, M.mem l k → ¬ Run.pattern M W n l x
def same (M : Sets.{u}) (W n k v : M.obj) :=
  ∀ i, M.mem i n → (M.atPair W k i ↔ M.atPair W v i)
def leader (M : Sets.{u}) (W n k v : M.obj) :=
  same M W n k v ∧ ∀ l, M.mem l k → ¬ same M W n l v

def histF (W x n k o : Nat) : Formula := .all (.imp (.mem 0 (n+1))
  (equiv (cell (W+1) (k+1) 0) (cell (x+1) 0 (o+1))))
def sameF (W n k v : Nat) : Formula := .all (.imp (.mem 0 (n+1))
  (equiv (cell (W+1) (k+1) 0) (cell (W+1) (v+1) 0)))
def leadF (W n k v : Nat) := both (sameF W n k v)
  (.all (.imp (.mem 0 (k+1)) (neg (sameF (W+1) (n+1) 0 (v+1)))))

variable {W x : M.obj}
include h
theorem lead_ok (s : Nat → M.obj) (W n k v : Nat) :
    (leadF W n k v).holds M.mem s ↔ leader M (s W) (s n) (s k) (s v) := by
  simp only [leadF,sameF,both_ok,all_ok,imp_ok,equiv_ok,neg_ok,mem_ok,cell_ok _ h,push,leader,same]

theorem prefix_exists (w : works M W) (rx : real M x) {n : M.obj} (nn : nat M n) :
    ∃ v, nat M v ∧ Run.pattern M W n v x := by
  obtain ⟨A,e⟩ := h.separation (cell 1 0 2) (push x fun _ => M.one) n
  obtain ⟨v,nv,g⟩ := select h w A n nn
  refine ⟨_,nv,?_⟩
  intro i ni
  have t := h.lt_nat nn ni
  rw [g i t,e,cell_ok _ h]
  simp only [ni,push,h.cell_app rx t,true_and]

theorem hist_exists (w : works M W) (rx : real M x) (n : O M) :
    ∃ k : O M, hist M W x n.val k.val := by
  obtain ⟨v,nv,u⟩ := prefix_exists h w rx n.property
  obtain ⟨A,e⟩ := h.separation (histF 1 2 3 0 4) (push W (push x (push n.val fun _ => M.one))) M.omega
  have m : ∀ k, M.mem k A ↔ nat M k ∧ Run.pattern M W n.val k x := by
    intro k
    rw [e]
    simp only [histF,all_ok,imp_ok,mem_ok,equiv_ok,cell_ok _ h,push]
    exact and_congr Iff.rfl (forall_congr' fun i => imp_congr_right fun e =>
      iff_congr Iff.rfl (h.cell_app rx (h.lt_nat n.property e) _))
  obtain ⟨k,t,g⟩ := h.foundation A (h.ne_empty ((m _).mpr ⟨nv,u⟩))
  obtain ⟨nk,c⟩ := (m _).mp t
  exact ⟨⟨k,nk⟩,c,fun l lk v => g l lk ((m _).mpr ⟨h.lt_nat nk lk,v⟩)⟩

theorem hist_unique {n k l : O M}
    (a : hist M W x n.val k.val) (b : hist M W x n.val l.val) : k = l := by
  rcases h.omega_ord.2.2 _ _ k.property l.property with e|e|e
  · exact Subtype.ext e
  · exact False.elim (b.2 _ e a.1)
  · exact False.elim (a.2 _ e b.1)

omit h in
theorem lead_iff {n v k : M.obj} (p : Run.pattern M W n v x) :
    leader M W n k v ↔ hist M W x n k := by
  have e : ∀ l, same M W n l v ↔ Run.pattern M W n l x :=
    fun _ => forall_congr' fun i => imp_congr_right fun b => iff_congr Iff.rfl (p i b)
  exact and_congr (e _) (forall_congr' fun l => imp_congr Iff.rfl (not_congr (e l)))

omit h in
theorem lead_up (j : Inner N M) (W n k v : N.obj) :
    leader M (j.i W) (j.i n) (j.i k) (j.i v) ↔ leader N W n k v := by
  have e : ∀ a, same M (j.i W) (j.i n) (j.i a) (j.i v) ↔ same N W n a v := by
    intro a
    unfold same
    exact bounded j _ _ _ (fun i => iff_congr (j.at_pair ..) (j.at_pair ..))
  exact and_congr (e _) (bounded j _ _ _ (fun l => not_congr (e l)))
end Brief824.Game
