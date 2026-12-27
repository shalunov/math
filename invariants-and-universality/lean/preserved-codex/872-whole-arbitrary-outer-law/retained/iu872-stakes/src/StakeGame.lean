import StakeSplit

/-! Actual natural moves. A first move is the frozen pairing of the new
denominator with the pair of offers. A second move selects a positive
offer by its bit. The next state is read off the last pair of moves. -/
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

variable {x y u v n w z l r j' : V}

def stCode (d l r : BN M) := h.bp d (h.bp l r)

def StakeRead (w z a d : V) :=
  ∃ i l r, M.Enc h.pairTable d i w ∧ M.Enc h.pairTable l r i ∧
    M.E M.zero a ∧ ((z = M.zero ∧ a = l) ∨ (z = M.succ M.zero ∧ a = r))

def StakeDeal (a d w : V) :=
  ∃ e p q i l r, M.AddTrace d d e ∧ M.AddTrace a a p ∧ M.AddTrace p p q ∧
    M.Enc h.pairTable e i w ∧ M.Enc h.pairTable l r i ∧
    M.Sub l e ∧ M.Sub r e ∧ M.AddTrace l r q

def StakeAt (x y n a d : V) :=
  (n = M.zero ∧ a = M.two ∧ d = M.succ (M.succ M.two)) ∨
  ∃ k w z, M.E k M.N ∧ n = M.succ k ∧ M.App x k w ∧ M.App y k z ∧ h.StakeRead w z a d

def Offered (x y n : V) :=
  ∃ a d w, h.StakeAt x y n a d ∧ M.App x n w ∧ h.StakeDeal a d w

def Accepted (x y n : V) := ∃ a d, h.StakeAt x y (M.succ n) a d

def Played (x y n : V) :=
  ∀ k, M.E k n → h.Offered x y k ∧ h.Accepted x y k

def StakeWin (T x y : V) :=
  (h.Played x y M.N ∧ M.E y T) ∨
  ∃ n, M.E n M.N ∧ h.Played x y n ∧ h.Offered x y n ∧ ¬ h.Accepted x y n

theorem st_read (d i j : BN M) :
    h.StakeRead (h.stCode d i j).val z u v ↔
      v = d.val ∧ M.E M.zero u ∧
        ((z = M.zero ∧ u = i.val) ∨ (z = M.succ M.zero ∧ u = j.val)) := by
  constructor
  · rintro ⟨_,_,_,e,f,p,q⟩
    obtain ⟨rfl,rfl⟩ := h.enc_inj e (h.benc d (h.bp i j))
    obtain ⟨rfl,rfl⟩ := h.enc_inj f (h.benc i j)
    exact ⟨rfl,p,q⟩
  · rintro ⟨rfl,p,q⟩
    exact ⟨_,_,_,h.benc d (h.bp i j),h.benc i j,p,q⟩

theorem st_deal (a d : BN M) :
    h.StakeDeal a.val d.val w ↔ ∃ i j, i ≼ D₂ d ∧ j ≼ D₂ d ∧
      i ⊞ j = D₄ a ∧ w = (h.stCode (D₂ d) i j).val := by
  constructor
  · rintro ⟨_,_,_,_,l,r,dd,aa,pp,e,f,sl,sr,g⟩
    obtain rfl := h.st_val d d dd
    obtain rfl := h.st_val a a aa
    obtain rfl := h.st_val (D₂ a) (D₂ a) pp
    obtain ⟨hl,hr,_⟩ := (h.pairTable_spec _ _ _).mp f
    let i : BN M := ⟨l,hl⟩
    let j : BN M := ⟨r,hr⟩
    obtain rfl := h.enc_val f (h.benc i j)
    exact ⟨i,j,sl,sr,Subtype.ext (h.st_val i j g).symm,h.enc_val e (h.benc (D₂ d) (h.bp i j))⟩
  · rintro ⟨i,j,li,lj,eq,rfl⟩
    exact ⟨_,_,_,_,_,_,h.st_trace d d,h.st_trace a a,h.st_trace (D₂ a) (D₂ a),
      h.benc (D₂ d) (h.bp i j),h.benc i j,li,lj,
      show M.AddTrace _ _ (D₄ a).val by rw [← eq]; exact h.st_trace i j⟩

theorem st_at_zero (x y : V) : h.StakeAt x y M.zero M.two (M.succ (M.succ M.two)) :=
  .inl ⟨rfl,rfl,rfl⟩

theorem st_at_next (hx : M.E x h.reals) (hy : M.E y h.reals) (hn : M.E n M.N)
    (xw : M.App x n w) (yz : M.App y n z) :
    h.StakeAt x y (M.succ n) u v ↔ h.StakeRead w z u v := by
  constructor
  · rintro (⟨e,_⟩|⟨_,_,_,_,e,f,g,p⟩)
    · exact (h.succ_ne_zero e).elim
    obtain rfl := h.succ_cancel e
    obtain rfl := h.app_unique (h.space_iff.mp hx) f xw
    obtain rfl := h.app_unique (h.space_iff.mp hy) g yz
    exact p
  · exact fun t => .inr ⟨n,w,z,hn,rfl,xw,yz,t⟩

theorem st_at_unique {s t : V} (hx : M.E x h.reals) (hy : M.E y h.reals)
    (one : h.StakeAt x y n u v) (two : h.StakeAt x y n s t) :
    u = s ∧ v = t := by
  rcases one with ⟨rfl,rfl,rfl⟩|⟨k,b,e,hk,rfl,f,g,o⟩
  · rcases two with ⟨_,rfl,rfl⟩|⟨_,_,_,_,eq,_⟩
    · exact ⟨rfl,rfl⟩
    · exact (h.succ_ne_zero eq.symm).elim
  have p := (h.st_at_next hx hy hk f g).mp two
  obtain ⟨_,_,_,a1,a2,_,choice⟩ := o
  obtain ⟨_,_,_,b1,b2,_,choice'⟩ := p
  obtain ⟨rfl,rfl⟩ := h.enc_inj a1 b1
  obtain ⟨rfl,rfl⟩ := h.enc_inj a2 b2
  refine ⟨?_,rfl⟩
  rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases choice' with ⟨e,rfl⟩|⟨e,rfl⟩
  · rfl
  · exact (h.succ_ne_zero e.symm).elim
  · exact (h.succ_ne_zero e).elim
  · rfl

theorem st_at_same (sx : M.Same n x u) (sy : M.Same n y v)
    (at' : h.StakeAt x y n l r) : h.StakeAt u v n l r := by
  rcases at' with z|⟨k,b,c,hk,rfl,f,g,e⟩
  · exact .inl z
  · exact .inr ⟨k,b,c,hk,rfl,(sx _ h.ord_next _).mp f,(sy _ h.ord_next _).mp g,e⟩

theorem st_offered (hx : M.E x h.reals) (hy : M.E y h.reals)
    (at' : h.StakeAt x y n u v) (xw : M.App x n w) :
    h.Offered x y n ↔ h.StakeDeal u v w := by
  constructor
  · rintro ⟨_,_,_,e,f,p⟩
    obtain ⟨rfl,rfl⟩ := h.st_at_unique hx hy e at'
    obtain rfl := h.app_unique (h.space_iff.mp hx) f xw
    exact p
  · exact fun p => ⟨_,_,_,at',xw,p⟩

theorem st_play_same (hn : M.E n M.N) (sx : M.Same n x u) (sy : M.Same n y v)
    (p : h.Played x y n) : h.Played u v n := by
  intro k hk
  obtain ⟨⟨_,_,_,a,f,r⟩,⟨_,_,b⟩⟩ := p _ hk
  have sub := (h.nat_props hn).2 _ hk
  have sub' := h.restrict_succ hn hk
  exact ⟨⟨_,_,_,h.st_at_same (same_cut sx sub) (same_cut sy sub) a,(sx _ hk _).mp f,r⟩,
    ⟨_,_,h.st_at_same (same_cut sx sub') (same_cut sy sub') b⟩⟩

theorem st_payoff (T : V) :
    ∃ W, M.Sub W (h.prod h.reals h.reals) ∧
      ∀ x y, M.E x h.reals → M.E y h.reals → (M.App W x y ↔ h.StakeWin T x y) := by
  obtain ⟨W,sub,e⟩ := h.graph h.reals h.reals (h.StakeWin T)
    (by unfold StakeWin Played Offered Accepted StakeAt StakeRead StakeDeal AddTrace Sub Enc; zf_form)
  exact ⟨W,sub,fun x y hx hy => (e x y).trans
    ⟨fun t => t.2.2, fun t => ⟨hx,hy,t⟩⟩⟩

end
end IU872.ZF.Ops.Model

