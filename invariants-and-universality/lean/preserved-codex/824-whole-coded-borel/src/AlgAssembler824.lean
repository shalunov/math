import AlgShift824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {i j a b n x y v : M.obj} {q : Program M}

def machineLine (q : Program M) (i op reg yes no : Nat) :=
  M.mem (number M i) q.len ∧ M.app q.op (number M i) = number M op ∧
  M.app q.reg (number M i) = number M reg ∧ M.app q.yes (number M i) = number M yes ∧
  M.app q.no (number M i) = number M no

include h
theorem fixed_table (f : Nat → Nat) (k : Nat) :
    ∃ T, M.Map T (number M k) M.omega ∧
      ∀ i, i < k → M.mem (number M i) (number M k) ∧ M.app T (number M i) = number M (f i) := by
  induction k with
  | zero => exact ⟨M.empty,⟨fun _ p => False.elim (h.empty_spec _ p),
        fun _ p => False.elim (h.empty_spec _ p)⟩,fun _ p => False.elim (Nat.not_lt_zero _ p)⟩
  | succ k ih =>
    obtain ⟨U,m,u⟩ := ih
    obtain ⟨T,l,b,g⟩ := grow_table h m (number_nat h (f k))
    refine ⟨T,l,?_⟩
    intro i e
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|t
    · exact ⟨(h.succ_iff ..).mpr (.inl rfl),b⟩
    exact ⟨(h.succ_iff ..).mpr (.inr (u i t).1),(g _ (u i t).1).trans (u i t).2⟩

theorem fixed_program (op reg yes no : Nat → Nat) (k : Nat) :
    ∃ q : Program M, program q ∧ ¬ M.mem (number M k) q.len ∧
      ∀ i, i < k → machineLine q i (op i) (reg i) (yes i) (no i) := by
  obtain ⟨O,mo,u⟩ := fixed_table h op k
  obtain ⟨R,mr,v⟩ := fixed_table h reg k
  obtain ⟨Y,my,w⟩ := fixed_table h yes k
  obtain ⟨N,mn,z⟩ := fixed_table h no k
  exact ⟨⟨_,O,R,Y,N⟩,⟨number_nat h k,mo,mr,my,mn⟩,h.no_loop _,
    fun i e => ⟨(u i e).1,(u i e).2,(v i e).2,(w i e).2,(z i e).2⟩⟩

variable {k l r : Nat}
theorem read_dec (z : machineLine q k 1 0 l r)
    (u : reached q y n (number M k) M.empty b) :
    reached q y n (number M l) M.empty b := by
  obtain ⟨v,p,m,x,t,u'⟩ := u
  refine ⟨v,flight_more h p z.1 (number_nat h l) m ?_,m,x,t,u'⟩
  refine ⟨fun _ _ _ => rfl,.inr (.inl ⟨z.2.1,.inl ⟨?_,z.2.2.2.1.symm,rfl⟩⟩)⟩
  rw [z.2.2.1]
  exact x

theorem read_take (z : machineLine q k 1 0 l r) (na : nat M a)
    (u : reached q y n (number M k) (M.succ a) b) :
    reached q y n (number M r) a b := by
  obtain ⟨v,p,m,x,t,u'⟩ := u
  obtain ⟨w,o,g,e⟩ := change_reg h m h.zero_nat na
  refine ⟨w,flight_more h p z.1 (number_nat h r) o ?_,o,e,
    (g M.one (h.succ_nat h.zero_nat) h.zero_ne_one.symm).trans t,fun i ni j l => (g i ni j).trans (u' i ni j l)⟩
  refine ⟨?_,.inr (.inl ⟨z.2.1,.inr ⟨?_,z.2.2.2.2.symm⟩⟩)⟩
  · rw [z.2.2.1]
    exact g
  · rw [z.2.2.1]
    exact x.trans (congrArg M.succ e.symm)

theorem read_inc (z : machineLine q k 0 1 l r)
    (u : reached q y n (number M k) a b) :
    reached q y n (number M l) a (M.succ b) := by
  obtain ⟨v,p,m,x,t,u'⟩ := u
  have o : nat M M.one := h.succ_nat h.zero_nat
  have nb : nat M b := t ▸ (m.2 _ o).1
  obtain ⟨w,mw,g,e⟩ := change_reg h m o (h.succ_nat nb)
  refine ⟨w,flight_more h p z.1 (number_nat h l) mw ?_,mw,
    (g _ h.zero_nat h.zero_ne_one).trans x,e,fun i ni j l => (g i ni l).trans (u' i ni j l)⟩
  refine ⟨?_,.inl ⟨z.2.1,z.2.2.2.1.symm,?_⟩⟩
  · rw [z.2.2.1]
    exact g
  · rw [z.2.2.1]
    exact e.trans (congrArg M.succ t.symm)

theorem read_bit {t : Nat} (z : machineLine q k 2 1 l r) (w : machineLine q l 0 0 r t)
    (ry : real M y) (u : reached q y n (number M k) M.empty b)
    (exit : ¬M.mem (number M r) q.len) (bit : M.app x n = M.app y b) :
    run q x y n := by
  obtain ⟨v,p,m,f,g,u'⟩ := u
  have o : nat M M.one := h.succ_nat h.zero_nat
  have nb : nat M b := g ▸ (m.2 _ o).1
  have high : ¬M.mem (M.app q.op (number M k)) M.two := by
    rw [z.2.1]
    exact h.no_loop _
  have z' : M.app v (M.app q.reg (number M k)) = b := by rw [z.2.2.1]; exact g
  have s' (j : Nat) (br : (M.app y b = M.one ∧ number M j = number M l) ∨
      (M.app y b = M.empty ∧ number M j = number M r)) : flight q y n (number M j) v := by
    refine flight_more h p z.1 (number_nat h j) m ⟨fun _ _ _ => rfl,.inr (.inr ⟨high,rfl,?_⟩)⟩
    rwa [z',z.2.2.2.1,z.2.2.2.2]
  rcases h.bool_choice (ry.2 b nb).1 with a|a
  · exact landed (b := b) ⟨v,s' r (.inr ⟨a,rfl⟩),m,f.trans (bit.trans a).symm,g,u'⟩ exit
  obtain ⟨W,mw,j,e⟩ := change_reg h m h.zero_nat o
  refine landed (b := b) ⟨W,flight_more h (s' l (.inl ⟨a,rfl⟩)) w.1 (number_nat h r) mw ?_,mw,
    e.trans (bit.trans a).symm,(j M.one o h.zero_ne_one.symm).trans g,fun i ni l s => (j i ni l).trans (u' i ni l s)⟩ exit
  refine ⟨?_,.inl ⟨w.2.1,w.2.2.2.1.symm,?_⟩⟩
  · rw [w.2.2.1]
    exact j
  · rw [w.2.2.1]
    exact e.trans (congrArg M.succ f.symm)
end Brief824.Degree
