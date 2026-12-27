import Degree824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {i j a b n x y v : M.obj} {q : Program M}

def flight (q : Program M) (y n i v : M.obj) :=
  ∃ k pc R, nat M k ∧ M.Map pc (M.succ k) M.omega ∧ M.Map R (M.succ k) (vectors M) ∧
    (∀ t, M.mem t (M.succ k) → regVec M (M.app R t)) ∧
    (M.app pc M.empty = M.empty ∧ M.app (M.app R M.empty) M.empty = n ∧
      ∀ t, nat M t → t ≠ M.empty → M.app (M.app R M.empty) t = M.empty) ∧
    (∀ t, M.mem t k → M.mem (M.app pc t) q.len ∧ step M y q.op q.reg q.yes q.no
      (M.app pc t) (M.app R t) (M.app pc (M.succ t)) (M.app R (M.succ t))) ∧
    M.app pc k = i ∧ M.app R k = v

def quiet (M : Sets.{u}) (v : M.obj) :=
  ∀ j, nat M j → j ≠ M.empty → j ≠ M.one → M.app v j = M.empty

def reached (q : Program M) (y n i a b : M.obj) :=
  ∃ v, flight q y n i v ∧ regVec M v ∧ M.app v M.empty = a ∧ M.app v M.one = b ∧ quiet M v

theorem landed (r : reached q y n i (M.app x n) b) (exit : ¬M.mem i q.len) :
    run q x y n := by
  obtain ⟨_,⟨k,P,R,t,m,u,l,⟨c,d,e⟩,s,rfl,rfl⟩,_,p,_,_⟩ := r
  exact ⟨k,P,R,_,t,m,u,l,c,d,e,s,exit,p⟩

include h
theorem grow_table {D k g z : M.obj} (mg : M.Map g k D) (mz : M.mem z D) :
    ∃ f, M.Map f (M.succ k) D ∧ M.app f k = z ∧
      ∀ t, M.mem t k → M.app f t = M.app g t := by
  let P := fun i v => (i = k ∧ v = z) ∨ (M.mem i k ∧ M.atPair g i v)
  have tot : ∀ x, M.mem x (M.succ k) → ∃ y, M.mem y D ∧ P x y ∧ ∀ t, P x t → t = y := by
    intro x e
    rcases (h.succ_iff ..).mp e with rfl|l
    · exact ⟨_,mz,.inl ⟨rfl,rfl⟩,fun _ p => (p.resolve_right fun w => h.no_loop _ w.1).2⟩
    · refine ⟨_,(mg.2 _ l).1,.inr ⟨l,(mg.2 _ l).2⟩,?_⟩
      rintro t (⟨rfl,_⟩|⟨_,p⟩)
      · exact False.elim (h.no_loop _ l)
      exact (h.fmap mg p).2.symm
  obtain ⟨f,m,s⟩ := h.tabulate P (either (both (.eq 2 3) (.eq 0 4))
    (both (.mem 2 3) (cell 5 2 0))) (push k (push z fun _ => g)) (by
      intro _ _ _ _
      simp only [either_ok,both_ok,eq_ok,mem_ok,cell_ok _ h,push,P]) tot
  refine ⟨f,m,((s k ((h.succ_iff ..).mpr (.inl rfl))).resolve_right
    fun w => h.no_loop _ w.1).2,?_⟩
  intro t l
  have p := (s t ((h.succ_iff ..).mpr (.inr l))).resolve_left
    (fun w => h.no_loop _ (show M.mem k k by rw [w.1] at l; exact l))
  exact (h.fmap mg p.2).2.symm

theorem vectors_mem (m : regVec M v) : M.mem v (vectors M) :=
  (same h).vec_mem m

theorem change_reg (m : regVec M v) (na : nat M a) (nb : nat M b) :
    ∃ w, regVec M w ∧ (∀ k, nat M k → k ≠ a → M.app w k = M.app v k) ∧ M.app w a = b := by
    let P := fun i z => (i = a ∧ z = b) ∨ (i ≠ a ∧ M.atPair v i z)
    have tot : ∀ x, nat M x → ∃ y, nat M y ∧ P x y ∧ ∀ t, P x t → t = y := by
      intro x nx
      by_cases e : x = a
      · exact ⟨_,nb,.inl ⟨e,rfl⟩,fun _ p => (p.resolve_right fun w => w.1 e).2⟩
      · exact ⟨_,(m.2 _ nx).1,.inr ⟨e,(m.2 _ nx).2⟩,
          fun _ p => (h.fmap m (p.resolve_left fun w => e w.1).2).2.symm⟩
    obtain ⟨w,t,s⟩ := h.tabulate P (either (both (.eq 2 3) (.eq 0 4))
      (both (neg (.eq 2 3)) (cell 5 2 0))) (push a (push b fun _ => v)) (by
        intro _ _ _ _
        simp only [either_ok,both_ok,eq_ok,neg_ok,cell_ok _ h,push,P]) tot
    exact ⟨w,t,fun k nk e => (h.fmap m ((s _ nk).resolve_left fun z => e z.1).2).2.symm,
      ((s a na).resolve_right fun z => z.1 rfl).2⟩

theorem flight_start (q : Program M) (y : M.obj) (nn : nat M n) :
    reached q y n M.empty n M.empty := by
  obtain ⟨U,t,e⟩ := h.tabulate (D := M.omega) (Y := M.omega) (fun _ z => z = M.empty)
    (.eq 0 3) (fun _ => M.empty) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ => ⟨_,h.zero_nat,rfl,fun _ v => v⟩)
  obtain ⟨v,m,s,u⟩ := change_reg h t h.zero_nat nn
  have empty (X : M.obj) : M.Map M.empty M.empty X :=
    ⟨fun _ a => False.elim (h.empty_spec _ a),fun _ a => False.elim (h.empty_spec _ a)⟩
  obtain ⟨P,mp,r,_⟩ := grow_table h (empty _) h.zero_nat
  obtain ⟨R,mr,w,_⟩ := grow_table h (empty _) (vectors_mem h m)
  refine ⟨v,⟨_,P,R,h.zero_nat,mp,mr,?_,⟨r,by rw [w,u],?_⟩,
    fun _ p => False.elim (h.empty_spec _ p),r,w⟩,m,u,?_,fun i ni ne _ => (s i ni ne).trans (e _ ni)⟩
  · intro i l
    obtain rfl := ((h.succ_iff ..).mp l).resolve_right (h.empty_spec _)
    rwa [w]
  · intro i ni ne
    rw [w,s i ni ne,e _ ni]
  · exact (s M.one (h.succ_nat h.zero_nat) (Ne.symm h.zero_ne_one)).trans (e _ (h.succ_nat h.zero_nat))

theorem flight_more {w : M.obj} (r : flight q y n i v) (il : M.mem i q.len)
    (nj : nat M j) (mw : regVec M w)
    (a : step M y q.op q.reg q.yes q.no i v j w) : flight q y n j w := by
  obtain ⟨k,P,R,nk,mp,mr,l,⟨c,d,e⟩,t,rfl,rfl⟩ := r
  obtain ⟨Q,mq,b,z⟩ := grow_table h mp nj
  obtain ⟨S,ms,u,g⟩ := grow_table h mr (vectors_mem h mw)
  have x := h.zero_le nk
  refine ⟨_,Q,S,h.succ_nat nk,mq,ms,?_,?_,?_,b,u⟩
  · intro i p
    rcases (h.succ_iff ..).mp p with rfl|r
    · rwa [u]
    · rw [g _ r]
      exact l _ r
  · rw [z _ x,g _ x]
    exact ⟨c,d,e⟩
  · intro i p
    rw [z _ p,g _ p]
    rcases (h.succ_iff ..).mp p with rfl|r
    · rw [b,u]
      exact ⟨il,a⟩
    · have m := (h.step_le nk (h.lt_nat nk r)).mpr r
      rw [z _ m,g _ m]
      exact t i r
end Brief824.Degree
