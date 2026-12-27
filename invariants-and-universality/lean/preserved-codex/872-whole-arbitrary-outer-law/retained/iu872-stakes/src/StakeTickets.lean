import StakeGlue

/-! A slot is an actual pair (binary word, ordinal). The same graph
records allowable slots for all internal depths and denominators. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 16000000
noncomputable section
local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d i j k : BN M}
local notation "D₂" => h.stDouble
local notation "D₄" => h.stFour
variable {T R A C x y n m u v t w z p q s l r : V} {b' : Bool}

variable {X Y H B W : V}

def TicketBook (b' : Bool) (A W : V) :=
  ∀ (n : V) (d : BN M) (p : V) (i : BN M), M.E n M.N → M.IsFun p n M.two →
    (M.App W (M.op n d.val) (M.op p i.val) ↔
      ∃ x y, h.Stock b' A x y n d (S i) ∧ M.Sub p y)

def Slotted (M : Ops V) (W n d X : V) :=
  ∀ z, M.E z X ↔ ∃ p i, z = M.op p i ∧ M.IsFun p n M.two ∧ M.E i d ∧
    M.App W (M.op n d) z

theorem st_tickets (b' : Bool) (A : V) : ∃ W, h.TicketBook b' A W := by
  let code := if b' then M.zero else M.succ M.zero
  let P := fun e f => ∃ n d p i x y a, e = M.op n d ∧ f = M.op p i ∧
    M.E a M.N ∧ Bud M A x y n a d ∧ M.Sub p y ∧
     ((code = M.zero ∧ ∃ k, M.AddTrace a (M.succ i) k ∧ M.Sub (M.succ k) d) ∨
      (¬ code = M.zero ∧ M.Sub (M.succ i) a))
  obtain ⟨W,_,ew⟩ := h.graph (h.prod M.N M.N) (h.prod (M.pow (h.prod M.N M.two)) M.N) P
    (by unfold P Bud Trim Quotes Ledger Same Sub AddTrace; zf_form)
  refine ⟨W,?_⟩
  intro n d p i hn fp
  have hp : M.E p (M.pow (h.prod M.N M.two)) := by
    apply h.pow.mpr
    intro e he
    obtain ⟨j,z,hj,hz,rfl⟩ := fp.1 _ he
    exact h.op_mem.mpr ⟨(h.nat_props hn).1 _ hj,hz⟩
  have yes : code = M.zero ↔ b' = true := by cases b' <;> simp [code,h.succ_ne_zero]
  constructor
  · intro e
    obtain ⟨_,_,_,_,_,_,x,y,a,g,k,ha,node,sub,cap⟩ := (ew _ _).mp e
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp g
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp k
    let j : BN M := ⟨a,ha⟩
    refine ⟨x,y,⟨j,node,?_⟩,sub⟩
    rcases cap with ⟨e,_,t,s⟩|⟨e,s⟩
    · rw [ite_eq_left (yes.mp e)]
      obtain rfl := h.st_val j (S i) t
      exact s
    · rw [ite_eq_right (fun b => e (yes.mpr b))]
      exact s
  · rintro ⟨x,y,⟨a,node,cap⟩,sub⟩
    refine (ew _ _).mpr ⟨h.op_mem.mpr ⟨hn,d.property⟩,h.op_mem.mpr ⟨hp,i.property⟩,
      n,d.val,p,i.val,x,y,a.val,rfl,rfl,a.property,node,sub,?_⟩
    split at cap
    · rename_i eq
      exact .inl ⟨yes.mpr eq,_,h.st_trace a (S i),cap⟩
    · rename_i ne
      exact .inr ⟨fun e => ne (yes.mp e),cap⟩

include h in
theorem st_slots (W n d : V) : ∃ X, Slotted M W n d X := by
  obtain ⟨X,e⟩ := h.sep (h.prod (h.space n M.two) d) (fun z => M.App W (M.op n d) z)
    (by zf_form)
  refine ⟨X,?_⟩
  intro z
  rw [e,h.prod_iff]
  constructor
  · rintro ⟨⟨p,i,hp,hi,rfl⟩,v⟩
    exact ⟨p,i,rfl,h.space_iff.mp hp,hi,v⟩
  · rintro ⟨p,i,rfl,hp,hi,v⟩
    exact ⟨⟨p,i,h.space_iff.mpr hp,hi,rfl⟩,v⟩

include h in
theorem st_slot_word (slots : Slotted M W n d.val X) (e : M.App X p t) :
    M.IsFun p n M.two ∧ M.E t d.val ∧ M.App W (M.op n d.val) (M.op p t) := by
  obtain ⟨_,_,eq,u⟩ := (slots _).mp e
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
  exact u

theorem st_max (d : BN M) (p X : V) (ex : ∃ i, M.E i d.val ∧ M.App X p i) :
    ∃ i : BN M, i ≺ d ∧ M.App X p i.val ∧ ∀ j, M.E j d.val → M.App X p j → M.E j (S i).val := by
  let P := fun m => (∃ i, M.E i m ∧ M.App X p i) →
    ∃ i, M.E i m ∧ M.App X p i ∧ ∀ j, M.E j m → M.App X p j → M.E j (M.succ i)
  have st (m) (_hm : M.E m M.N) (ih : P m) : P (M.succ m) := by
    intro exists'
    by_cases e : M.App X p m
    · exact ⟨m,h.ord_next,e,fun _ j _ => j⟩
    have lo (j) (hj : M.E j (M.succ m)) (xj : M.App X p j) :=
      (h.succ.mp hj).resolve_right (fun r => e (r ▸ xj))
    obtain ⟨j,hj,xj⟩ := exists'
    obtain ⟨i,hi,xi,ok⟩ := ih ⟨_,lo _ hj xj,xj⟩
    exact ⟨i,h.succ.mpr (.inl hi),xi,fun l hl xl => ok l (lo _ hl xl) xl⟩
  obtain ⟨i,hi,xi,ok⟩ := h.nat_ind P (by unfold P; zf_form)
    (fun ⟨_,e,_⟩ => (h.empty e).elim) st d.property ex
  exact ⟨⟨i,(h.nat_props d.property).1 _ hi⟩,hi,xi,ok⟩

end
end IU872.ZF.Ops.Model

