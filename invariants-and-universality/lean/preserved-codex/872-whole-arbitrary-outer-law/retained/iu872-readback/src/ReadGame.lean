import ReadCharge

/-! Solovay's game, in the original membership model. The two coordinate
maps below have a common internal Baire source and the exact prefix bound
of a first-player response. The range of the first coordinate is large
in the original prefix-cover sense. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {R T f g : V}

theorem select_strategy (ad : h.AD) (hk : M.E k M.N)
    (big : ∀ O, h.PrefixCap k h.tape O → ∃ t, M.E t h.tape ∧ M.E t A ∧ ¬ M.E t O)
    (total : ∀ r, M.E r h.tape → M.E r A → ∃ t, M.E t h.tape ∧ M.App G r t)
    (tab : h.CapGraph T) (allows : ∀ n l, M.App f n l → h.Allows k n l) :
    ∃ S, M.Strat false S ∧ ∀ x y, M.E x h.reals → M.E y h.reals →
      M.Follows false S y x → h.SelectWin A G f T x y := by
  obtain ⟨W,sub,ew⟩ := h.select_payoff A G f T
  rcases ad W sub with ⟨S,hs,win⟩|⟨S,hs,win⟩
  · exact ⟨S,hs,fun x y hx hy e => (ew x y hx hy).mp (win x hx y hy e)⟩
  obtain ⟨R,rep⟩ := h.replies_exists true S
  obtain ⟨O,cap,all⟩ := h.bill_cover hk hs rep tab allows
  obtain ⟨r,hr,ra,no⟩ := big _ cap
  obtain ⟨t,ht,rt⟩ := total r hr ra
  obtain ⟨x,hx,pair⟩ := h.two_tapes hr ht
  obtain ⟨y,hy,fol,_⟩ := h.response hs hx
  apply False.elim
  apply win _ hx _ hy fol
  refine (ew _ _ hx hy).mpr ⟨r,t,hr,ht,pair,ra,rt,?_⟩
  intro n B hn ban rb
  obtain ⟨j,hj,ticket⟩ := h.ticket_exists hn hr ht
  exact no (all j B hj ⟨n,x,y,r,t,hn,(rep _ _).mpr ⟨hx,hy,fol⟩,hr,ht,pair,ticket,ban⟩ r rb)

structure Reading (A G R : V) : Prop where
  exists_pair : ∀ y, M.E y h.reals → ∃ r t, M.App R y (M.op r t)
  typed : ∀ y r t, M.App R y (M.op r t) →
    M.E y h.reals ∧ M.E r h.tape ∧ M.E t h.tape ∧ M.E r A ∧ M.App G r t
  continuous : ∀ y z r t u v n, M.App R y (M.op r t) → M.App R z (M.op u v) →
    M.E n M.N → M.Same n y z → M.Same (M.succ n) r u ∧ M.Same (M.succ n) t v
  large : ∃ k, M.E k M.N ∧ ∀ O, h.PrefixCap k h.tape O →
    ∃ y r t, M.App R y (M.op r t) ∧ ¬ M.E r O

theorem solovay_reading (ad : h.AD) (big : h.TapeLarge A)
    (total : ∀ r, M.E r h.tape → M.E r A → ∃ t, M.E t h.tape ∧ M.App G r t) :
    ∃ R, h.Reading A G R := by
  obtain ⟨k,hk,positive⟩ := big
  obtain ⟨f,ff,allows⟩ := h.price_schedule hk
  obtain ⟨T,tab⟩ := h.cap_table
  obtain ⟨S,hs,win⟩ := h.select_strategy ad hk positive total tab allows
  obtain ⟨W,rep⟩ := h.replies_exists false S
  let p := fun y w => ∃ r t x, w = M.op r t ∧ M.App W y x ∧ M.E r h.tape ∧ M.E t h.tape ∧
    h.TwoTapes x r t ∧ M.E r A ∧ M.App G r t ∧
    ∀ n B, M.E n M.N → h.Bans f T y n B → ¬ M.E r B
  obtain ⟨R,_,er⟩ := h.graph h.reals (h.prod h.tape h.tape) p
    (by unfold p TwoTapes Bans Panel Label DigitsRel Enc; zf_form)
  have unpack {y r t} (e : M.App R y (M.op r t)) :
      M.E y h.reals ∧ M.E r h.tape ∧ M.E t h.tape ∧ M.E r A ∧ M.App G r t ∧
      (∃ x, M.App W y x ∧ h.TwoTapes x r t) ∧
      ∀ n B, M.E n M.N → h.Bans f T y n B → ¬ M.E r B := by
    obtain ⟨hy,_,_,_,x,eq,wx,hr,ht,pair,ra,rt,ok⟩ := (er _ _).mp e
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
    exact ⟨hy,hr,ht,ra,rt,⟨_,wx,pair⟩,ok⟩
  have ex (y) (hy : M.E y h.reals) : ∃ r t, M.App R y (M.op r t) := by
    obtain ⟨x,hx,fol,_⟩ := h.response hs hy
    obtain ⟨r,t,hr,ht,pair,ra,rt,ok⟩ := win _ _ hx hy fol
    exact ⟨r,t,(er _ _).mpr ⟨hy,h.op_mem.mpr ⟨hr,ht⟩,r,t,x,rfl,
      (rep _ _).mpr ⟨hy,hx,fol⟩,hr,ht,pair,ra,rt,ok⟩⟩
  refine ⟨R,ex,?_,?_,?_⟩
  · intro y r t e
    obtain ⟨hy,hr,ht,ra,rt,_⟩ := unpack e
    exact ⟨hy,hr,ht,ra,rt⟩
  · intro y z r t u v n e d hn same
    obtain ⟨_,hr,ht,_,_,⟨x,wx,pair⟩,_⟩ := unpack e
    obtain ⟨hz,hu,hv,_,_,⟨x',wx',pair'⟩,_⟩ := unpack d
    obtain ⟨_,hx,a⟩ := (rep _ _).mp wx
    obtain ⟨_,hx',a'⟩ := (rep _ _).mp wx'
    exact h.two_decode (h.ind.2 _ hn) hx hr ht hu hv pair pair'
      (h.strategy_same hs hz hx hx' a a' hn same)
  · obtain ⟨j,hj,fj,un⟩ := ff.2 _ h.ind.1
    refine ⟨j,hj,?_⟩
    intro O cap
    obtain ⟨y,hy,ban⟩ := h.ban_cover ff tab (O:=O) (fun _ e => (un _ e).symm ▸ cap)
    obtain ⟨r,t,e⟩ := ex y hy
    refine ⟨y,r,t,e,?_⟩
    intro ro
    obtain ⟨n,B,hn,b,rb⟩ := ban r ro
    exact (unpack e).2.2.2.2.2.2 n B hn b rb

end
end IU872.ZF.Ops.Model

