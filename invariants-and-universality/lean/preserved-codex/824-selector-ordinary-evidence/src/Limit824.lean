import Bound824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.Approx
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M) {W d b : M.obj} {D : System M}

def chain (D : System M) (W d b : M.obj) :=
  ∀ k, nat M k → extend D W (M.app d k) (M.app b k) (M.app d (M.succ k)) (M.app b (M.succ k))

include h
theorem inductionNat (P : M.obj → Prop) (p : Formula) (s : Nat → M.obj)
    (e : ∀ x, nat M x → (p.holds M.mem (push x s) ↔ P x))
    (b : P M.empty) (a : ∀ x, nat M x → P x → P (M.succ x)) :
    ∀ x, nat M x → P x := by
  obtain ⟨A,f⟩ := h.separation p s M.omega
  have u : M.inductiveSet A := by
    refine ⟨(f _).mpr ⟨h.zero_nat,(e _ h.zero_nat).mpr b⟩,?_⟩
    intro i hi
    obtain ⟨ni,q⟩ := (f _).mp hi
    exact (f _).mpr ⟨h.succ_nat ni,(e _ (h.succ_nat ni)).mpr (a _ ni ((e _ ni).mp q))⟩
  exact fun x nx => (e _ nx).mp ((f _).mp (h.infinity.2 _ u x nx)).2

theorem high (md : regVec M d) (a : chain D W d b) :
    ∀ k, nat M k → M.mem k (M.app d (M.succ k)) := by
  let q := someQ (someQ (both (Path.F.inc 2 1) (both (cell 3 1 0) (.mem 2 0))))
  refine inductionNat h _ q (fun _ => d) ?_ ?_ ?_
  · intro k nk
    simp only [q,some_ok,both_ok,Path.F.inc_ok h _,cell_ok _ h,mem_ok,push]
    constructor
    · rintro ⟨_,_,rfl,e,r⟩
      rw [(h.fmap md e).2]
      exact r
    · exact fun u => ⟨_,_,rfl,(md.2 _ (h.succ_nat nk)).2,u⟩
  · have v := (a _ h.zero_nat).1
    rcases (h.succ_iff ..).mp (h.zero_le (md.2 _ h.zero_nat).1) with e|e
    · exact Eq.mpr (congrArg (fun x => M.mem x (M.app d (M.succ M.empty))) e) v
    · exact Address.lt_trans h (md.2 _ (h.succ_nat h.zero_nat)).1 e v
  · intro k nk p
    have r := (h.step_le (md.2 _ (h.succ_nat nk)).1 nk).mpr p
    have e := (a _ (h.succ_nat nk)).1
    rcases (h.succ_iff ..).mp r with eq|i
    · exact Eq.mpr (congrArg (fun x => M.mem x (M.app d (M.succ (M.succ k)))) eq) e
    · exact Address.lt_trans h (md.2 _ (h.succ_nat (h.succ_nat nk))).1 i e

theorem later (md : regVec M d) (mb : regVec M b) (a : chain D W d b)
    {k i : M.obj} (ik : M.mem i (M.app d k)) : ∀ l, nat M l → M.mem k l →
      M.mem i (M.app d l) ∧ (M.atPair W (M.app b l) i ↔ M.atPair W (M.app b k) i) := by
  let q : Formula := .imp (.mem 1 0) (someQ (someQ
    (both (cell 5 2 1) (both (cell 6 2 0) (both (.mem 4 1)
      (equiv (cell 7 0 4) (cell 7 8 4)))))))
  let s := push k (push i (push d (push b (push W fun _ => M.app b k))))
  refine inductionNat h _ q s ?_ ?_ ?_
  · intro l nl
    simp only [q,s,imp_ok,mem_ok,some_ok,both_ok,cell_ok _ h,equiv_ok,push]
    constructor
    · intro r kl
      obtain ⟨x,y,lx,ly,ix,e⟩ := r kl
      rw [(h.fmap md lx).2,(h.fmap mb ly).2]
      exact ⟨ix,e⟩
    · intro r kl
      obtain ⟨p,t⟩ := r kl
      exact ⟨_,_,(md.2 _ nl).2,(mb.2 _ nl).2,p,t⟩
  · exact fun m => False.elim (h.empty_spec _ m)
  intro l nl r kl
  have old : M.mem i (M.app d l) ∧ (M.atPair W (M.app b l) i ↔ M.atPair W (M.app b k) i) := by
    rcases (h.succ_iff ..).mp kl with rfl|p
    · exact ⟨ik,Iff.rfl⟩
    exact r p
  exact ⟨Address.lt_trans h (md.2 _ (h.succ_nat nl)).1 old.1 (a _ nl).1,
    ((a _ nl).2 _ old.1).1.symm.trans old.2⟩
end Brief824.Approx
