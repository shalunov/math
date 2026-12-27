import PlugRead824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {q : Program M} {b d x n : M.obj}
include h
theorem step_unique (p : program q) {i j l s t u : M.obj}
    (hi : M.mem i q.len) (mt : regVec M t) (mu : regVec M u)
    (a : step M x q.op q.reg q.yes q.no i s j t)
    (b : step M x q.op q.reg q.yes q.no i s l u) :
    j = l ∧ t = u := by
  have z := h.zero_ne_one
  have zt : M.mem M.empty M.two := (h.succ_iff ..).mpr (.inr ((h.succ_iff ..).mpr (.inl rfl)))
  have ot : M.mem M.one M.two := (h.succ_iff ..).mpr (.inl rfl)
  have na := (p.2.2.1.2 _ hi).1
  have ne (w : M.obj) : M.succ w ≠ M.empty := by
    intro e
    have hh := (h.succ_iff w w).mpr (.inl rfl)
    exact h.empty_spec _ (e ▸ hh)
  have inj := Path.succ_inj h (mt.2 _ na).1 (mu.2 _ na).1
  have nt := ne (M.app t (M.app q.reg i))
  have nu := ne (M.app u (M.app q.reg i))
  have arg : j = l ∧ M.app t (M.app q.reg i) = M.app u (M.app q.reg i) := by
    have v := a.2
    have w := b.2
    grind
  refine ⟨arg.1,h.graph_ext mt mu ?_⟩
  intro k nk
  by_cases e : k = M.app q.reg i
  · exact e.symm ▸ arg.2
  exact (a.1 k nk e).trans (b.1 k nk e).symm

theorem common_cell {g f A B C D i : M.obj} (mg : M.Map g A B) (mf : M.Map f C D)
    (u : M.mem i A) (v : M.mem i C) :
    (∃ k, M.atPair g i k ∧ M.atPair f i k) ↔ M.app g i = M.app f i := by
  constructor
  · exact fun ⟨_,a,b⟩ => (h.fmap mg a).2.trans (h.fmap mf b).2.symm
  · intro e
    exact ⟨_,(mg.2 _ u).2,e.symm ▸ (mf.2 _ v).2⟩

theorem run_unique (p : program q) (a : run q b x n) (f : run q d x n) :
    M.app b n = M.app d n := by
  obtain ⟨k,P,R,B,nk,mp,mr,rt,sp,sz,sr,t,w,o⟩ := a
  obtain ⟨l,Q,S,C,nl,mq,ms,st,sq,sy,ss,v,u,r⟩ := f
  let H := fun i => M.mem i (M.succ k) → M.mem i (M.succ l) →
    M.app P i = M.app Q i ∧ M.app R i = M.app S i
  have e : ∀ i, nat M i → H i := by
    refine h.omega_induction H (.imp (.mem 0 1) (.imp (.mem 0 2)
      (both (someQ (both (cell 4 1 0) (cell 5 1 0))) (someQ (both (cell 6 1 0) (cell 7 1 0))))))
      (push (M.succ k) (push (M.succ l) (push P (push Q (push R fun _ => S))))) ?_ ?_ ?_
    · intro i
      change (_ → _ → _) ↔ (_ → _ → _)
      apply forall_congr'
      intro ik
      apply forall_congr'
      intro il
      simp only [both_ok,some_ok,cell_ok _ h,push]
      exact and_congr (common_cell h mp mq ik il) (common_cell h mr ms ik il)
    · intro ik il
      refine ⟨sp.trans sq.symm,h.graph_ext (rt _ ik) (st _ il) ?_⟩
      intro i ni
      by_cases hi : i = M.empty
      · subst i
        exact sz.trans sy.symm
      exact (sr i ni hi).trans (ss i ni hi).symm
    · intro i ni ih hk hl
      have ik := (h.step_le nk ni).mp hk
      have il := (h.step_le nl ni).mp hl
      obtain ⟨eq,eq'⟩ := ih ((h.succ_iff ..).mpr (.inr ik)) ((h.succ_iff ..).mpr (.inr il))
      obtain ⟨hi,tr⟩ := t i ik
      have tr' := (v i il).2
      rw [← eq,← eq'] at tr'
      exact step_unique h p hi (rt _ hk) (st _ hl) tr tr'
  rcases h.omega_ord.2.2 _ _ nk nl with eq|kl|lk
  · subst l
    rw [← o,← r,(e k nk ((h.succ_iff ..).mpr (.inl rfl)) ((h.succ_iff ..).mpr (.inl rfl))).2]
  · have q' := (e k nk ((h.succ_iff ..).mpr (.inl rfl)) ((h.succ_iff ..).mpr (.inr kl))).1
    exact False.elim (w (q'.symm ▸ (v k kl).1))
  · have q' := (e l nl ((h.succ_iff ..).mpr (.inr lk)) ((h.succ_iff ..).mpr (.inl rfl))).1
    exact False.elim (u (q' ▸ (t l lk).1))
end Brief824.Degree
