import Arithmetic872
import FirstHit872

/-!
The inverse of the number pairing used for the relative-recursion clauses.
The square layers are traversed by climbing the first coordinate, turning
the corner, and then climbing the second coordinate.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model) {a b c d m n i j k l : V}

include h
set_option maxHeartbeats 3000000

theorem add_eq (ha : M.E a M.N) (hb : M.E b M.N)
    (ac : M.AddTrace a b c) (ad : M.AddTrace a b d) : c = d := by
  obtain ⟨_,_,_,u⟩ := h.add_total ha hb
  exact (u _ ac).trans (u _ ad).symm

theorem mul_eq (ha : M.E a M.N) (hb : M.E b M.N)
    (ac : M.MulTrace a b c) (ad : M.MulTrace a b d) : c = d := by
  obtain ⟨_,_,_,u⟩ := h.mul_total ha hb
  exact (u _ ac).trans (u _ ad).symm

theorem add_left_step (ha : M.E a M.N) (hi : M.E i M.N) (p : M.AddTrace a i n) :
    M.AddTrace (M.succ a) i (M.succ n) := by
  refine h.nat_ind (fun i => ∀ n, M.AddTrace a i n →
    M.AddTrace (M.succ a) i (M.succ n)) (by unfold AddTrace; zf_form) ?_ ?_ hi n p
  · intro n hn
    rw [h.add_eq ha h.ind.1 hn (h.add_peano ha).1]
    exact (h.add_peano (h.ind.2 _ ha)).1
  · intro i hi ih n hn
    obtain ⟨m,_,e,_⟩ := h.add_total ha hi
    rw [h.add_eq ha (h.ind.2 _ hi) hn ((h.add_peano ha).2 _ _ hi e)]
    exact (h.add_peano (h.ind.2 _ ha)).2 _ _ hi (ih m e)

theorem add_swap (ha : M.E a M.N) (hm : M.E m M.N) (hi : M.E i M.N)
    (hj : M.E j M.N) (mj : M.AddTrace m a j) (mn : M.AddTrace m i n)
    (jk : M.AddTrace j i k) : M.AddTrace n a k := by
  refine h.nat_ind (fun i => ∀ n k, M.AddTrace m i n → M.AddTrace j i k → M.AddTrace n a k)
    (by unfold AddTrace; zf_form) ?_ ?_ hi n k mn jk
  · intro n k en ek
    rw [h.add_eq hm h.ind.1 en (h.add_peano hm).1,h.add_eq hj h.ind.1 ek (h.add_peano hj).1]
    exact mj
  · intro i hi ih n k en ek
    obtain ⟨u,hu,eu,_⟩ := h.add_total hm hi
    obtain ⟨v,_,ev,_⟩ := h.add_total hj hi
    rw [h.add_eq hm (h.ind.2 _ hi) en ((h.add_peano hm).2 _ _ hi eu),
        h.add_eq hj (h.ind.2 _ hi) ek ((h.add_peano hj).2 _ _ hi ev)]
    exact h.add_left_step hu ha (ih u v eu ev)

theorem mul_left_step (ha : M.E a M.N) (hi : M.E i M.N)
    (am : M.MulTrace a i m) (mn : M.AddTrace m i n) : M.MulTrace (M.succ a) i n := by
  refine h.nat_ind (fun i => ∀ m n, M.MulTrace a i m → M.AddTrace m i n →
    M.MulTrace (M.succ a) i n) (by unfold MulTrace AddTrace; zf_form) ?_ ?_ hi m n am mn
  · intro m n em en
    obtain rfl := h.mul_eq ha h.ind.1 em (h.mul_peano ha).1
    rw [h.add_eq h.ind.1 h.ind.1 en (h.add_peano h.ind.1).1]
    exact (h.mul_peano (h.ind.2 _ ha)).1
  · intro i hi ih m n em en
    obtain ⟨u,hu,eu,_⟩ := h.mul_total ha hi
    obtain ⟨v,hv,ev,_⟩ := h.add_total hu hi
    obtain ⟨w,hw,ew,_⟩ := h.add_total hu ha
    obtain ⟨t,_,et,_⟩ := h.add_total hw hi
    obtain rfl := h.mul_eq ha (h.ind.2 _ hi) em ((h.mul_peano ha).2 _ _ _ hi eu ew)
    rw [h.add_eq hw (h.ind.2 _ hi) en ((h.add_peano hw).2 _ _ hi et)]
    exact (h.mul_peano (h.ind.2 _ ha)).2 _ _ _ hi (ih _ _ eu ev)
      ((h.add_peano hv).2 _ _ ha (h.add_swap ha hu hi hw ew ev et))

theorem square_next (ha : M.E a M.N) (am : M.MulTrace a a m)
    (mn : M.AddTrace m a n) (nk : M.AddTrace n a k) :
    M.MulTrace (M.succ a) (M.succ a) (M.succ k) := by
  obtain ⟨v,hv,ev,u⟩ := h.mul_total ha ha
  obtain rfl := u _ am
  obtain ⟨w,hw,ew,u'⟩ := h.add_total hv ha
  obtain rfl := u' _ mn
  exact (h.mul_peano (h.ind.2 _ ha)).2 _ _ _ ha (h.mul_left_step ha ha ev ew)
    ((h.add_peano hw).2 _ _ ha nk)

open Classical in
noncomputable def shellNext (M : Ops V) (a b : V) : V × V :=
  if M.E a b then
    if M.succ a = b then (b,M.zero) else (M.succ a,b)
  else
    if a = b then (M.zero,M.succ a) else (a,M.succ b)

theorem nat_asymm (ha : M.E a M.N) (ba : M.E b a) : ¬ M.E a b :=
  fun ab => h.nonmem_self ((h.nat_props ha).2 _ ba _ ab)

theorem shell_previous (ha : M.E a M.N) (hb : M.E b M.N) :
    (a = M.zero ∧ b = M.zero) ∨
      ∃ i j, M.E i M.N ∧ M.E j M.N ∧ shellNext M i j = (a,b) := by
  by_cases ab : M.E a b
  · right
    rcases h.predecessor ha with rfl|⟨i,hi,rfl⟩
    · rcases h.predecessor hb with rfl|⟨j,hj,rfl⟩
      · exact (h.empty ab).elim
      · refine ⟨j,j,hj,hj,?_⟩
        simp [shellNext,h.nonmem_self]
    · have ib := (h.nat_props hb).2 _ ab _ h.ord_next
      have ne : M.succ i ≠ b := fun e => h.nonmem_self (e ▸ ab)
      refine ⟨i,b,hi,hb,?_⟩
      simp [shellNext,ib,ne]
  · rcases h.predecessor hb with rfl|⟨j,hj,rfl⟩
    · rcases h.predecessor ha with rfl|⟨i,hi,rfl⟩
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨i,_,hi,ha,by simp [shellNext,h.ord_next]⟩
    · have ja := h.ord_prev ha ((h.compare_nat ha hb).resolve_left ab)
      have ne : a ≠ j := fun e => h.nonmem_self (e ▸ ja)
      exact .inr ⟨a,j,ha,hj,by simp [shellNext,h.nat_asymm ha ja,ne]⟩

theorem shell_next (e : M.Enc h.pairTable a b k) :
    M.Enc h.pairTable (shellNext M a b).1 (shellNext M a b).2 (M.succ k) := by
  obtain ⟨ha,hb,hk,s⟩ := (h.pairTable_spec _ _ _).mp e
  have hk' := h.ind.2 _ hk
  apply (h.pairTable_spec _ _ _).mpr
  rcases s with ⟨ab,m,am,mk⟩|⟨ab,m,n,am,mn,nk⟩
  · obtain ⟨u,hu,_,eu⟩ := h.mul_total hb hb
    obtain rfl := eu _ am
    have step := (h.add_peano hu).2 _ _ ha mk
    by_cases t : M.succ a = b
    · rw [show shellNext M a b = (b,M.zero) by simp [shellNext,ab,t]]
      rw [t] at step
      exact ⟨hb,h.ind.1,hk',.inr ⟨h.empty,_,_,am,step,(h.add_peano hk').1⟩⟩
    · rw [show shellNext M a b = (M.succ a,b) by simp [shellNext,ab,t]]
      exact ⟨h.ind.2 _ ha,hb,hk',.inl ⟨(h.succ.mp (h.ord_step hb ab)).resolve_right t,_,am,step⟩⟩
  · by_cases t : a = b
    · subst b
      rw [show shellNext M a a = (M.zero,M.succ a) by simp [shellNext,h.nonmem_self]]
      exact ⟨h.ind.1,h.ind.2 _ ha,hk',
        .inl ⟨h.ord_zero ha,_,h.square_next ha am mn nk,(h.add_peano hk').1⟩⟩
    · rw [show shellNext M a b = (a,M.succ b) by simp [shellNext,ab,t]]
      have hn : M.E n M.N := by
        obtain ⟨_,ft,_,v,_⟩ := mn
        exact (h.app_mem ft v).2
      have ns : ¬ M.E a (M.succ b) := fun e => (h.succ.mp e).elim ab t
      exact ⟨ha,h.ind.2 _ hb,hk',.inr ⟨ns,_,_,am,mn,(h.add_peano hn).2 _ _ hb nk⟩⟩

theorem shell_previous_code (e : M.Enc h.pairTable a b k) :
    (a = M.zero ∧ b = M.zero ∧ k = M.zero) ∨
      ∃ i j l, M.Enc h.pairTable i j l ∧ shellNext M i j = (a,b) ∧ k = M.succ l := by
  obtain ⟨ha,hb,_,_⟩ := (h.pairTable_spec _ _ _).mp e
  obtain ⟨_,_,_,u⟩ := h.pair_table_total ha hb
  rcases h.shell_previous ha hb with ⟨rfl,rfl⟩|⟨i,j,hi,hj,p⟩
  · have ez : M.Enc h.pairTable M.zero M.zero M.zero := by
      have z := h.ind.1
      have a := (h.add_peano z).1
      exact (h.pairTable_spec _ _ _).mpr
        ⟨z,z,z,.inr ⟨h.empty,_,_,(h.mul_peano z).1,a,a⟩⟩
    exact .inl ⟨rfl,rfl,(u _ e).trans (u _ ez).symm⟩
  · obtain ⟨l,_,t,_⟩ := h.pair_table_total hi hj
    have en := h.shell_next t
    rw [p] at en
    exact .inr ⟨i,j,l,t,p,(u _ e).trans (u _ en).symm⟩

/-- Each internal natural decodes into exactly one pair of internal naturals. -/
theorem unpair_total (hk : M.E k M.N) :
    ∃ a b, M.Enc h.pairTable a b k ∧
      ∀ i j, M.Enc h.pairTable i j k → i = a ∧ j = b := by
  refine h.nat_ind (fun k => ∃ a b, M.Enc h.pairTable a b k ∧
    ∀ i j, M.Enc h.pairTable i j k → i = a ∧ j = b)
    (by unfold Enc; zf_form) ?_ ?_ hk
  · have z := h.ind.1
    have a := (h.add_peano z).1
    refine ⟨M.zero,M.zero,(h.pairTable_spec _ _ _).mpr
      ⟨z,z,z,.inr ⟨h.empty,_,_,(h.mul_peano z).1,a,a⟩⟩,?_⟩
    intro i j e
    rcases h.shell_previous_code e with ⟨ei,ej,_⟩|⟨_,_,_,_,_,ek⟩
    · exact ⟨ei,ej⟩
    · exact (h.succ_ne_zero ek.symm).elim
  · rintro k _ ⟨a,b,e,u⟩
    refine ⟨_,_,h.shell_next e,?_⟩
    intro i j t
    rcases h.shell_previous_code t with ⟨_,_,ek⟩|⟨c,d,l,el,p,ek⟩
    · exact (h.succ_ne_zero ek).elim
    · obtain rfl := h.succ_cancel ek
      obtain ⟨rfl,rfl⟩ := u _ _ el
      rw [p]
      exact ⟨rfl,rfl⟩

end IU872.ZF.Ops.Model
