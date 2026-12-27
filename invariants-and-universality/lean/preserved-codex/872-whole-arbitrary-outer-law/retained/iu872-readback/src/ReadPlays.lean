import ReadBans

/-! Moves by the first player code two bits at a time. A second-player
reply is charged only if it decodes to a clopen set of the assigned
price. Every move, including a malformed reply, has an interpretation. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {f T : V}

def TwoTapes (x r t : V) := ∀ i, M.E i M.N →
  ∃ a b c, M.App r i a ∧ M.App t i b ∧ M.Enc h.pairTable a b c ∧ M.App x i c

theorem two_tapes (hr : M.E r h.tape) (ht : M.E t h.tape) :
    ∃ x, M.E x h.reals ∧ h.TwoTapes x r t := by
  let p := fun i c => ∃ a b, M.App r i a ∧ M.App t i b ∧ M.Enc h.pairTable a b c
  have tot (i) (hi : M.E i M.N) : ∃ c, M.E c M.N ∧ p i c ∧ ∀ v, M.E v M.N → p i v → v = c := by
    obtain ⟨a,ha,ia,ua⟩ := (h.space_iff.mp hr).2 _ hi
    obtain ⟨b,hb,ib,ub⟩ := (h.space_iff.mp ht).2 _ hi
    have sn : M.Sub M.two M.N := (h.nat_props (h.ind.2 _ (h.ind.2 _ h.ind.1))).1
    obtain ⟨c,hc,e,un⟩ := h.pair_table_total (sn _ ha) (sn _ hb)
    refine ⟨c,hc,⟨a,b,ia,ib,e⟩,?_⟩
    rintro w _ ⟨_,_,a',b',code⟩
    obtain rfl := ua _ a'
    obtain rfl := ub _ b'
    exact un _ code
  obtain ⟨x,fx,ex⟩ := h.function M.N M.N p (by unfold p Enc; zf_form) tot
  refine ⟨x,h.space_iff.mpr fx,?_⟩
  intro i hi
  obtain ⟨c,_,ic,_⟩ := fx.2 _ hi
  obtain ⟨_,_,a,b,ia,ib,e⟩ := (ex _ _).mp ic
  exact ⟨a,b,c,ia,ib,e,ic⟩

theorem two_same (hn : M.E n M.N) (hx : M.E x h.reals) (hy : M.E y h.reals)
    (ht : M.E t h.tape)
    (p : h.TwoTapes x r t) (q : h.TwoTapes y u v)
    (e : M.Same n r u) (f : M.Same n t v) (hu : M.E u h.tape) :
    M.Same n x y := by
  intro i hi w
  have ni := (h.nat_props hn).1 _ hi
  obtain ⟨a,b,c,ia,ib,abc,ic⟩ := p _ ni
  obtain ⟨a',b',c',ia',ib',abc',ic'⟩ := q _ ni
  obtain rfl := h.app_unique (h.space_iff.mp hu) ((e _ hi _).mp ia) ia'
  obtain rfl := h.app_unique (h.space_iff.mp ht) ib ((f _ hi _).mpr ib')
  obtain rfl := h.enc_val abc abc'
  exact ⟨fun a => h.app_unique (h.space_iff.mp hx) ic a ▸ ic',
    fun a => h.app_unique (h.space_iff.mp hy) ic' a ▸ ic⟩

theorem two_decode (hn : M.E n M.N) (hx : M.E x h.reals)
    (hr : M.E r h.tape) (ht : M.E t h.tape) (hu : M.E u h.tape) (hv : M.E v h.tape)
    (p : h.TwoTapes x r t) (q : h.TwoTapes y u v) (e : M.Same n x y)
    : M.Same n r u ∧ M.Same n t v := by
  have comp (i) (hi : M.E i n) : ∃ a b, M.App r i a ∧ M.App u i a ∧ M.App t i b ∧ M.App v i b := by
    have ni := (h.nat_props hn).1 _ hi
    obtain ⟨a,b,c,ia,ib,abc,ic⟩ := p _ ni
    obtain ⟨a',b',c',ia',ib',abc',ic'⟩ := q _ ni
    obtain rfl := h.app_unique (h.space_iff.mp hx) ic ((e _ hi _).mpr ic')
    obtain ⟨rfl,rfl⟩ := h.enc_inj abc abc'
    exact ⟨_,_,ia,ia',ib,ib'⟩
  constructor
  · intro i hi w
    obtain ⟨_,_,a,b,_⟩ := comp _ hi
    exact ⟨fun t => h.app_unique (h.space_iff.mp hr) a t ▸ b,
      fun t => h.app_unique (h.space_iff.mp hu) b t ▸ a⟩
  · intro i hi w
    obtain ⟨_,_,_,_,a,b⟩ := comp _ hi
    exact ⟨fun t => h.app_unique (h.space_iff.mp ht) a t ▸ b,
      fun t => h.app_unique (h.space_iff.mp hv) b t ▸ a⟩

def SelectWin (A G f T x y : V) := ∃ r t,
  M.E r h.tape ∧ M.E t h.tape ∧ h.TwoTapes x r t ∧ M.E r A ∧ M.App G r t ∧
  ∀ n B, M.E n M.N → h.Bans f T y n B → ¬ M.E r B

theorem select_payoff (A G f T : V) :
    ∃ W, M.Sub W (h.prod h.reals h.reals) ∧
      ∀ x y, M.E x h.reals → M.E y h.reals → (M.App W x y ↔ h.SelectWin A G f T x y) := by
  obtain ⟨W,sub,ew⟩ := h.graph h.reals h.reals (h.SelectWin A G f T)
    (by unfold SelectWin TwoTapes Bans Panel Label DigitsRel Enc; zf_form)
  exact ⟨W,sub,fun x y hx hy => (ew _ _).trans ((and_iff_right hx).trans (and_iff_right hy))⟩

end
end IU872.ZF.Ops.Model

