import StakeStrategy

/-! The state table is a set of pairs. The first component records
two full streams and a prefix length. Only plays following the specified
strategy and legal up to that length enter the table. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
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

def Ledger (M : Ops V) (A x y n p q : V) :=
  M.App A (M.op (M.op x y) n) (M.op p q)

def IsLedger (R A : V) :=
  ∀ x y n p q, Ledger M A x y n p q ↔
    M.App R x y ∧ M.E n M.N ∧ h.Played x y n ∧ h.StakeAt x y n p q

theorem st_ledger (str : h.StakeStrategy T R b') : ∃ A, h.IsLedger R A := by
  let Q := fun e f => ∃ x y n p q, e = M.op (M.op x y) n ∧ f = M.op p q ∧
    M.App R x y ∧ h.Played x y n ∧ h.StakeAt x y n p q
  obtain ⟨A,_,ea⟩ := h.graph (h.prod (h.prod h.reals h.reals) M.N) (h.prod M.N M.N) Q
    (by unfold Q Played Accepted Offered StakeAt StakeRead StakeDeal AddTrace Sub Enc; zf_form)
  refine ⟨A,?_⟩
  intro x y n p q
  unfold Ledger
  rw [ea]
  constructor
  · rintro ⟨e,_,_,_,_,_,_,f,g,u,ok,w⟩
    obtain ⟨j,rfl⟩ := h.op_inj.mp f
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp j
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp g
    exact ⟨u,(h.op_mem.mp e).2,ok,w⟩
  · rintro ⟨u,hn,ok,w⟩
    obtain ⟨hx,hy⟩ := str.typed _ _ u
    obtain ⟨a,d,at',_,_⟩ := h.st_live str u hn ok
    obtain ⟨rfl,rfl⟩ := h.st_at_unique hx hy w at'
    exact ⟨h.op_mem.mpr ⟨h.op_mem.mpr ⟨hx,hy⟩,hn⟩,h.op_mem.mpr ⟨a.property,d.property⟩,
      _,_,_,_,_,rfl,rfl,u,ok,at'⟩

def Quotes (M : Ops V) (A x y n z p : V) :=
  ∃ u v q, Ledger M A u v (M.succ n) p q ∧ M.Same n x u ∧ M.Same n y v ∧ M.App v n z

def Cheapest (M : Ops V) (A x y n z p : V) :=
  Quotes M A x y n z p ∧ ∀ t, Quotes M A x y n z t → M.Sub p t

def Trim (M : Ops V) (A x y n : V) :=
  ∀ i, M.E i n → ∀ t p q, M.App y i t → Ledger M A x y (M.succ i) p q →
    ∀ w, Quotes M A x y i t w → M.Sub p w

def Bud (M : Ops V) (A x y n p q : V) :=
  Ledger M A x y n p q ∧ Trim M A x y n

end
end IU872.ZF.Ops.Model

