import ReadPlays

/-! Against a fixed second-player strategy, all possible legal bans
together fit the original price. A ticket determines the round and
both histories, hence the reply at that round. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {R T f : V}

def Replies (second : Bool) (S R : V) := ∀ x y, M.App R x y ↔
  M.E x h.reals ∧ M.E y h.reals ∧ M.Follows second S x y

theorem replies_exists (b : Bool) (S : V) : ∃ R, h.Replies b S R := by
  obtain ⟨R,_,e⟩ := h.graph h.reals h.reals (M.Follows b S)
    (FO.follows b .c (.prev .root) .last)
  exact ⟨R,e⟩

def Bill (R f T j B : V) := ∃ n x y r t, M.E n M.N ∧ M.App R x y ∧
  M.E r h.tape ∧ M.E t h.tape ∧ h.TwoTapes x r t ∧ h.Ticket n r t j ∧ h.Bans f T y n B

theorem bill_eq (hs : M.Strat true S) (rep : h.Replies true S R)
    (bill : h.Bill R f T j B) (bill' : h.Bill R f T j C) : B = C := by
  obtain ⟨n,x,y,r,t,hn,xy,hr,ht,p,tk,a,_,na,_,_,code⟩ := bill
  obtain ⟨m,x',y',r',t',_,xy',hr',ht',q,tk',b,_,mb,_,_,code'⟩ := bill'
  obtain ⟨rfl,sr,st⟩ := h.ticket_same hr ht hr' ht' tk tk'
  obtain ⟨hx,hy,e⟩ := (rep _ _).mp xy
  obtain ⟨hx',hy',e'⟩ := (rep _ _).mp xy'
  have sn := h.ind.2 _ hn
  have same := h.two_same sn hx hx' ht p q sr st hr'
  have reply : M.Same (M.succ n) y y' := h.strategy_same hs hx' hy hy' e e' sn same
  obtain rfl := h.app_unique (h.space_iff.mp hy') ((reply _ h.ord_next _).mp na) mb
  exact h.panel_eq code code'

theorem bill_price (tab : h.CapGraph T) (allows : ∀ n l, M.App f n l → h.Allows k n l)
    (bill : h.Bill R f T j B) (add : M.AddTrace k j a) : h.PrefixCap (M.succ a) h.tape B := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,tk,_,_,_,nl,lb,_⟩ := bill
  have cap := ((tab _ _).mp lb).2
  exact h.cap_smaller cap (allows _ _ nl _ _ _ _ tk add) (h.cap_open cap) (fun _ e => e)

theorem bill_cover (hk : M.E k M.N) (hs : M.Strat true S) (rep : h.Replies true S R)
    (tab : h.CapGraph T) (allows : ∀ n l, M.App f n l → h.Allows k n l) :
    ∃ O, h.PrefixCap k h.tape O ∧ ∀ j B, M.E j M.N → h.Bill R f T j B → M.Sub B O := by
  obtain ⟨W,_,ew⟩ := h.graph M.N (M.pow h.tape) (h.Bill R f T)
    (by unfold Bill TwoTapes Ticket Bans Panel Label DigitsRel Enc; zf_form)
  let p := fun j U => ∀ t, M.E t U ↔ M.E t h.tape ∧ ∃ B, M.App W j B ∧ M.E t B
  have tot (j) (_ : M.E j M.N) : ∃ U, M.E U (M.pow h.tape) ∧ p j U ∧
      ∀ V', M.E V' (M.pow h.tape) → p j V' → V' = U := by
    obtain ⟨U,eu⟩ := h.sep h.tape (fun t => ∃ B, M.App W j B ∧ M.E t B) (by zf_form)
    exact ⟨U,h.pow.mpr fun _ e => ((eu _).mp e).1,eu,fun _ _ ev =>
      h.ext fun t => (ev t).trans (eu t).symm⟩
  obtain ⟨g,fg,eg⟩ := h.function M.N (M.pow h.tape) p (by unfold p; zf_form) tot
  have price (j U a) (_ : M.E j M.N) (ju : M.App g j U) (add : M.AddTrace k j a) :
      h.PrefixCap (M.succ a) h.tape U := by
    have eu := ((eg _ _).mp ju).2.2
    by_cases ex : ∃ B, M.App W j B
    · obtain ⟨B,jb⟩ := ex
      obtain ⟨_,hb,bi⟩ := (ew _ _).mp jb
      have eq : U = B := by
        apply h.ext
        intro t
        refine (eu _).trans ⟨?_,fun tb => ⟨h.pow.mp hb _ tb,B,jb,tb⟩⟩
        rintro ⟨_,C,jc,tc⟩
        exact h.bill_eq hs rep (((ew _ _).mp jc).2.2) bi ▸ tc
      exact eq.symm ▸ h.bill_price tab allows bi add
    · have eq : U = M.zero := h.ext fun t => ⟨fun tu => by
        obtain ⟨_,B,jb,_⟩ := (eu _).mp tu
        exact (ex ⟨B,jb⟩).elim,fun e => (h.empty e).elim⟩
      exact eq.symm ▸ h.cap_nothing _
  obtain ⟨O,cap,cover⟩ := h.prefix_union hk fg price
  refine ⟨O,cap,?_⟩
  intro j B hj bi
  obtain ⟨a,_,add,_⟩ := h.add_total hk hj
  have sub := (h.bill_price tab allows bi add).1
  obtain ⟨U,_,ju,_⟩ := fg.2 _ hj
  exact fun t tb => cover _ _ ju _ ((((eg _ _).mp ju).2.2 t).mpr
    ⟨sub _ tb,B,(ew _ _).mpr ⟨hj,h.pow.mpr sub,bi⟩,tb⟩)

end
end IU872.ZF.Ops.Model

