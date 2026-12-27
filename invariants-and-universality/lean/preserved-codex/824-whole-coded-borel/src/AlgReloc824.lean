import AlgJoin824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {n y x a v A : M.obj} {q p : Program M}

def relocation (p q : Program M) (A : M.obj) :=
  regVec M A ∧ (∀ i, nat M i → (M.mem (M.app A i) q.len ↔ M.mem i p.len)) ∧
  ∀ i, M.mem i p.len →
    M.app q.op (M.app A i) = M.app p.op i ∧ M.app q.reg (M.app A i) = M.app p.reg i ∧
    M.app q.yes (M.app A i) = M.app A (M.app p.yes i) ∧
    M.app q.no (M.app A i) = M.app A (M.app p.no i)

theorem shift_step (r : relocation p q A) {i j s t : M.obj} (il : M.mem i p.len)
    (w : step M y p.op p.reg p.yes p.no i s j t) :
    step M y q.op q.reg q.yes q.no (M.app A i) s (M.app A j) t := by
  obtain ⟨o,g,b,c⟩ := r.2.2 i il
  unfold step at *
  rw [o,g,b,c]
  exact ⟨w.1,w.2.imp (fun h' => ⟨h'.1,congrArg _ h'.2.1,h'.2.2⟩) (fun h' =>
    h'.imp (fun z => ⟨z.1,z.2.imp (fun a' => ⟨a'.1,congrArg _ a'.2.1,a'.2.2⟩)
      (fun a' => ⟨a'.1,congrArg _ a'.2⟩)⟩)
    (fun z => ⟨z.1,z.2.1,z.2.2.imp (fun t' => ⟨t'.1,congrArg _ t'.2⟩)
      (fun t' => ⟨t'.1,congrArg _ t'.2⟩)⟩))⟩

include h
theorem dispatch (pr : program q) (ry : real M y) (r : relocation p q A)
    (e : reached q y n (M.app A M.empty) a M.empty)
    {z : M.obj} (g : run p x y a) (eq : M.app z n = M.app x a) : run q z y n := by
  obtain ⟨k,P,R,B,nk,mp,mr,rows,c,d,o,t,l,f⟩ := g
  have s := h.zero_le nk
  have b : flight q y n (M.app A M.empty) (M.app R M.empty) := by
    obtain ⟨v,g',m,u,w,z⟩ := e
    have eq : v = M.app R M.empty := by
      refine h.graph_ext m (rows _ s) ?_
      intro i ni
      by_cases a' : i = M.empty
      · subst i
        exact u.trans d.symm
      rw [o _ ni a']
      by_cases t' : i = M.one
      · subst i
        exact w
      exact z i ni a' t'
    exact eq ▸ g'
  let U := push P (push R (push A (push (M.succ k) (flightCtx q y n))))
  let F := Formula.imp (.mem 0 4) (Run.F.fetch 1 0
    (Run.F.fetch 4 0 (Run.F.fetch 4 2 flightF)))
  have extend : ∀ i, nat M i → M.mem i (M.succ k) →
      flight q y n (M.app A (M.app P i)) (M.app R i) := by
    refine h.omega_induction _ F U ?_ ?_ ?_
    · intro i
      unfold F
      rw [imp_ok,mem_ok]
      apply imp_congr_right
      intro ik
      change M.mem i (M.succ k) at ik
      have t' := (mp.2 i ik).1
      simp only [Run.F.fetch,some_ok,both_ok,cell_ok _ h,push,U,h.cell_app mp ik,
        h.cell_app mr ik,h.cell_app r.1 t',Run.F.exists_at]
      exact flight_ok h pr ry n _ _ _ _ _ _ _ _
    · intro _
      rw [c]
      exact b
    intro i ni ih si
    have ix := (h.step_le nk ni).mp si
    have u := (h.succ_iff ..).mpr (.inr ix)
    exact flight_more h (ih u) ((r.2.1 _ (mp.2 i u).1).mpr (t i ix).1)
      (r.1.2 _ (mp.2 _ si).1).1 (rows _ si) (shift_step r (t i ix).1 (t i ix).2)
  have w := (h.succ_iff k k).mpr (.inl rfl)
  obtain ⟨j,Q,S,nj,mq,ms,v,⟨u,h₀,h₁⟩,g',i',s'⟩ := extend k nk w
  exact ⟨j,Q,S,_,nj,mq,ms,v,u,h₀,h₁,g',
    fun b' => l ((r.2.1 _ (mp.2 k w).1).mp (i' ▸ b')),
    (congrArg (fun W => M.app W M.empty) s').trans (f.trans eq.symm)⟩
end Brief824.Degree
