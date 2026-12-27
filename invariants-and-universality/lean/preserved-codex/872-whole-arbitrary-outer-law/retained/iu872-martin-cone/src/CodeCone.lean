import Shell872

/-!
Coding a natural-move strategy by a binary tape inside an arbitrary model.
The length belongs to the code because repeated pairings can map zeros to zero.
The invalid-query convention makes the lookup total without changing the
answer on a single legal position.
-/

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {b : Bool} {n p q p' q' r o x y c d a a' w v i j k l S t : V}

private theorem unpair_eq (e : M.Enc h.pairTable x y c) (f : M.Enc h.pairTable i j c) :
    x = i ∧ y = j := by
  obtain ⟨_,_,_,u⟩ := h.unpair_total ((h.pairTable_spec _ _ _).mp e).2.2.1
  exact ⟨(u _ _ e).1.trans (u _ _ f).1.symm, (u _ _ e).2.trans (u _ _ f).2.symm⟩

set_option maxHeartbeats 3000000

/-- A trace stores the nested pairs of successive (opponent, response) moves. -/
def Hist (r o n c : V) : Prop :=
  ∃ f, M.IsFun f (M.succ n) M.N ∧ M.App f M.zero M.zero ∧ M.App f n c ∧
    ∀ i, M.E i n → ∃ u w v j k, M.App f i u ∧ M.App o i w ∧ M.App r i v ∧
      M.Enc h.pairTable w v j ∧ M.Enc h.pairTable u j k ∧ M.App f (M.succ i) k

theorem hist_fo (r o : V) : M.FO (fun z : V × V => h.Hist r o z.1 z.2) := by
  unfold Hist Enc
  zf_form

theorem hist_zero (r o : V) : h.Hist r o M.zero M.zero := by
  obtain ⟨t,ft,tz,te,_⟩ := h.iter_zero M.zero h.ind.1
  exact ⟨t,ft,tz,te,fun _ hi => (h.empty hi).elim⟩

private theorem hist_append (hh : h.Hist r o n c) (av : M.App r n v) (aw : M.App o n w)
    (ej : M.Enc h.pairTable w v j) (ek : M.Enc h.pairTable c j k) :
    h.Hist r o (M.succ n) k := by
  obtain ⟨f,ff,fz,fc,fs⟩ := hh
  obtain ⟨g,fg,gk,ext⟩ := h.extend_trace ff ((h.pairTable_spec _ _ _).mp ek).2.2.1
  refine ⟨g,fg,ext _ _ fz,gk,?_⟩
  intro i hi
  rcases h.succ.mp hi with hi | rfl
  · obtain ⟨u,x,y,a,d,fu,ox,ry,ea,ed,fd⟩ := fs _ hi
    exact ⟨u,x,y,a,d,ext _ _ fu,ox,ry,ea,ed,ext _ _ fd⟩
  · exact ⟨c,w,v,j,k,ext _ _ fc,aw,av,ej,ek,gk⟩

theorem hist_step (_hr : M.E r h.reals) (_ho : M.E o h.reals) (_hn : M.E n M.N)
    (hh : h.Hist r o n c) (av : M.App r n v) (aw : M.App o n w)
    (ej : M.Enc h.pairTable w v j) (ek : M.Enc h.pairTable c j k) :
    h.Hist r o (M.succ n) k := h.hist_append hh av aw ej ek

/-- Every legal finite pair of histories has a code, including all nonstandard lengths. -/
theorem hist_exists (hn : M.E n M.N) (fp : M.IsFun p n M.N) (fq : M.IsFun q n M.N) :
    ∃ c, M.E c M.N ∧ h.Hist p q n c := by
  let P := fun i => M.E i (M.succ n) → ∃ c, M.E c M.N ∧ h.Hist p q i c
  have fo : M.FO P := by
    unfold P
    apply FO.imp
    · zf_form
    apply FO.ex
    exact .and (.mem .last .c) (FO.subst₂ (p := h.Hist p q) (h.hist_fo p q) (.prev .root) .last)
  refine h.nat_ind P fo (fun _ => ⟨_,h.ind.1,h.hist_zero p q⟩) ?_ hn h.ord_next
  intro i _ ih hi
  have i0 := h.ord_prev hn hi
  obtain ⟨u,hu,hs⟩ := ih (h.succ.mpr (.inl i0))
  obtain ⟨v,hv,av,_⟩ := fp.2 _ i0
  obtain ⟨w,hw,aw,_⟩ := fq.2 _ i0
  obtain ⟨j,hj,ej,_⟩ := h.pair_table_total hw hv
  obtain ⟨k,hk,ek,_⟩ := h.pair_table_total hu hj
  exact ⟨k,hk,h.hist_append hs av aw ej ek⟩

private theorem hist_inputs (hn : M.E n M.N)
    (fp : M.IsFun p n M.N) (fq : M.IsFun q n M.N)
    (fp' : M.IsFun p' n M.N) (fq' : M.IsFun q' n M.N)
    (e : h.Hist p q n c) (e' : h.Hist p' q' n c) : p = p' ∧ q = q' := by
  obtain ⟨f,ff,_,fc,sf⟩ := e
  obtain ⟨g,fg,_,gc,sg⟩ := e'
  -- Equality at a stage implies agreement on all preceding moves.
  let P := fun i => M.E i (M.succ n) → ∀ a, M.App f i a → M.App g i a →
    ∀ j, M.E j i → ∀ v, (M.App p j v → M.App p' j v) ∧ (M.App q j v → M.App q' j v)
  have step : ∀ i, M.E i M.N → P i → P (M.succ i) := by
    intro i _ ih hi a fa ga j hj v
    have i0 := h.ord_prev hn hi
    obtain ⟨u,x,y,k,b,fu,qx,py,ek,eb,fb⟩ := sf _ i0
    obtain ⟨u',x',y',k',b',gu,qx',py',ek',eb',gb⟩ := sg _ i0
    obtain rfl := (h.app_unique ff fb fa).trans (h.app_unique fg ga gb)
    obtain ⟨rfl,rfl⟩ := h.unpair_eq eb eb'
    obtain ⟨rfl,rfl⟩ := h.unpair_eq ek ek'
    rcases h.succ.mp hj with hj | rfl
    · exact ih (h.succ.mpr (.inl i0)) _ fu gu _ hj v
    · exact ⟨fun pv => h.app_unique fp py pv ▸ py',fun qv => h.app_unique fq qx qv ▸ qx'⟩
  have zero : P M.zero := fun _ _ _ _ _ hj => (h.empty hj).elim
  have eq := h.nat_ind P (by unfold P; zf_form) zero step hn h.ord_next c fc gc
  exact ⟨h.fun_ext fp fp' (fun j hj v => (eq _ hj v).1),
    h.fun_ext fq fq' (fun j hj v => (eq _ hj v).2)⟩

theorem hist_restrict (hh : h.Hist r o n c) (hp : M.Pref n r p) (hq : M.Pref n o q) :
    h.Hist p q n c := by
  obtain ⟨f,ff,fz,fc,sf⟩ := hh
  refine ⟨f,ff,fz,fc,?_⟩
  intro i hi
  obtain ⟨u,w,v,j,k,fu,ow,rv,ej,ek,fk⟩ := sf _ hi
  exact ⟨u,w,v,j,k,fu,(hq _).mpr ⟨i,w,hi,ow,rfl⟩,(hp _).mpr ⟨i,v,hi,rv,rfl⟩,ej,ek,fk⟩

/-- The query packages the round number, the history trace value and the
opponent's current move. Player I ignores that last move in `Pos`. -/
def PosIndex (b : Bool) (l d : V) : Prop :=
  ∃ j w n c p q, M.Enc h.pairTable j w l ∧ M.Enc h.pairTable n c j ∧
    M.IsFun p n M.N ∧ M.IsFun q n M.N ∧ d = M.Pos b p q w ∧ h.Hist p q n c

private theorem posIndex_fo (b : Bool) :
    M.FO (fun z : V × V => h.PosIndex b z.1 z.2) := by
  unfold PosIndex Hist Enc
  apply FO.ex
  apply FO.ex
  apply FO.ex
  apply FO.ex
  apply FO.ex
  apply FO.ex
  apply FO.and
  · zf_form
  apply FO.and
  · zf_form
  apply FO.and
  · zf_form
  apply FO.and
  · zf_form
  apply FO.and
  · exact .eq (.prev (.prev (.prev (.prev (.prev (.prev .last))))))
      (Term.pos b (.prev .last) .last (.prev (.prev (.prev (.prev .last)))))
  · zf_form

theorem posIndex_legal (e : h.PosIndex b l d) : M.Legal b d := by
  obtain ⟨j,w,n,c,p,q,el,ej,fp,fq,ed,_⟩ := e
  exact ⟨n,p,q,w,((h.pairTable_spec _ _ _).mp ej).1,fp,fq,
    ((h.pairTable_spec _ _ _).mp el).2.1,ed⟩

theorem legal_index (hd : M.Legal b d) : ∃ l, M.E l M.N ∧ h.PosIndex b l d := by
  obtain ⟨n,p,q,w,hn,fp,fq,hw,ed⟩ := hd
  obtain ⟨c,hc,hist⟩ := h.hist_exists hn fp fq
  obtain ⟨j,hj,ej,_⟩ := h.pair_table_total hn hc
  obtain ⟨l,hl,el,_⟩ := h.pair_table_total hj hw
  exact ⟨l,hl,j,w,n,c,p,q,el,ej,fp,fq,ed,hist⟩

theorem posIndex_unique (e : h.PosIndex b l x) (e' : h.PosIndex b l y) : x = y := by
  obtain ⟨j,w,n,c,p,q,el,ej,fp,fq,rfl,hist⟩ := e
  obtain ⟨j',w',n',c',p',q',el',ej',fp',fq',rfl,hist'⟩ := e'
  obtain ⟨rfl,rfl⟩ := h.unpair_eq el el'
  obtain ⟨rfl,rfl⟩ := h.unpair_eq ej ej'
  obtain ⟨rfl,rfl⟩ := h.hist_inputs ((h.pairTable_spec _ _ _).mp ej).1 fp fq fp' fq' hist hist'
  rfl

private def lookupMove (b : Bool) (S l v : V) :=
  (∃ d, h.PosIndex b l d ∧ M.App S d v) ∨ (¬ ∃ d, h.PosIndex b l d) ∧ v = M.zero

private theorem lookupMove_fo (b : Bool) (S : V) :
    M.FO (fun z : V × V => h.lookupMove b S z.1 z.2) := by
  have dec : M.FO (fun z : (V × V) × V => h.PosIndex b z.1.1 z.2) :=
    FO.subst₂ (p := h.PosIndex b) (h.posIndex_fo b) (.prev (.prev .root)) .last
  unfold lookupMove
  exact .or (.ex (.and dec (.app .c .last (.prev .last))))
    (.and (.neg (.ex dec)) (.eq .last .c))

private theorem lookupMove_total (hs : M.Strat b S) (l : V) :
    ∃ v, M.E v M.N ∧ h.lookupMove b S l v ∧ ∀ w, h.lookupMove b S l w → w = v := by
  by_cases e : ∃ d, h.PosIndex b l d
  · obtain ⟨d,hd⟩ := e
    obtain ⟨v,hv,sv,u⟩ := hs.2 d (h.posIndex_legal hd)
    refine ⟨v,hv,.inl ⟨d,hd,sv⟩,?_⟩
    rintro w (⟨d',hd',sw⟩ | ⟨bad,_⟩)
    · exact u _ (h.posIndex_unique hd' hd ▸ sw)
    · exact (bad ⟨d,hd⟩).elim
  · refine ⟨M.zero,h.ind.1,.inr ⟨e,rfl⟩,?_⟩
    rintro w (⟨d,hd,_⟩ | ⟨_,ew⟩)
    · exact (e ⟨d,hd⟩).elim
    · exact ew

/-- Each query has one answer. At every legal position the zero bit
characterizes membership in the original strategy graph itself. -/
def StrategyTape (b : Bool) (S t : V) : Prop :=
  M.E t h.tape ∧
  (∀ l, M.E l M.N → ∃ v k, M.Enc h.pairTable l v k ∧ M.App t k M.zero ∧
    ∀ v' k', M.Enc h.pairTable l v' k' → M.App t k' M.zero → v' = v) ∧
  ∀ d l v k, h.PosIndex b l d → M.Enc h.pairTable l v k →
    (M.App t k M.zero ↔ M.App S d v)

private theorem lookup_tape (b : Bool) (S : V) :
    ∃ t, M.E t h.tape ∧ ∀ l v k, M.Enc h.pairTable l v k →
      (M.App t k M.zero ↔ h.lookupMove b S l v) := by
  let valid := fun k => ∃ l v, M.Enc h.pairTable l v k ∧ h.lookupMove b S l v
  have fo : M.FO valid := by
    unfold valid
    apply FO.ex
    apply FO.ex
    apply FO.and
    · unfold Enc
      zf_form
    · exact FO.subst₂ (p := h.lookupMove b S) (h.lookupMove_fo b S) (.prev .last) .last
  obtain ⟨A,mem⟩ := h.sep M.N valid fo
  let bit := fun k u => (M.E k A ∧ u = M.zero) ∨ (¬ M.E k A) ∧ u = M.succ M.zero
  let B := M.succ (M.succ M.zero)
  have bz : M.E M.zero B := h.succ.mpr (.inl h.ord_next)
  have tot : ∀ k, M.E k M.N → ∃ u, M.E u B ∧ bit k u ∧
      ∀ u', M.E u' B → bit k u' → u' = u := by
    intro k _
    by_cases e : M.E k A
    · refine ⟨_,bz,.inl ⟨e,rfl⟩,?_⟩
      rintro u _ (⟨_,rfl⟩|⟨bad,_⟩)
      · rfl
      · exact (bad e).elim
    · refine ⟨_,h.ord_next,.inr ⟨e,rfl⟩,?_⟩
      rintro u _ (⟨bad,_⟩|⟨_,rfl⟩)
      · exact (e bad).elim
      · rfl
  obtain ⟨t,ft,ev⟩ := h.function _ _ bit (by unfold bit; zf_form) tot
  refine ⟨t,h.space_iff.mpr ft,?_⟩
  intro l v k ek
  have hk := ((h.pairTable_spec _ _ _).mp ek).2.2.1
  constructor
  · intro z
    rcases ((ev _ _).mp z).2.2 with ⟨ok,_⟩|⟨_,bad⟩
    · obtain ⟨l',v',ek',a⟩ := ((mem _).mp ok).2
      obtain ⟨rfl,rfl⟩ := h.unpair_eq ek ek'
      exact a
    · exact (h.succ_ne_zero bad.symm).elim
  · intro ok
    exact (ev _ _).mpr ⟨hk,bz,.inl ⟨(mem _).mpr ⟨hk,l,v,ek,ok⟩,rfl⟩⟩

theorem strategy_tape_exists (hs : M.Strat b S) : ∃ t, h.StrategyTape b S t := by
  obtain ⟨t,ht,ev⟩ := h.lookup_tape b S
  refine ⟨t,ht,?_,?_⟩
  · intro l hl
    obtain ⟨v,hv,a,u⟩ := h.lookupMove_total hs l
    obtain ⟨k,_,ek,_⟩ := h.pair_table_total hl hv
    exact ⟨v,k,ek,(ev _ _ _ ek).mpr a,fun _ _ e z => u _ ((ev _ _ _ e).mp z)⟩
  · intro d l v k hd ek
    rw [ev _ _ _ ek]
    constructor
    · rintro (⟨d',hd',sv⟩|⟨bad,_⟩)
      · exact h.posIndex_unique hd' hd ▸ sv
      · exact (bad ⟨d,hd⟩).elim
    · exact fun sv => .inl ⟨d,hd,sv⟩

/-- Decoding is exact at every legal history, independently of whether it
ever occurs in a play obeying the strategy. -/
theorem strategy_decode (ht : h.StrategyTape b S t) (hd : M.Legal b d) :
    ∃ l, M.E l M.N ∧ h.PosIndex b l d ∧
      ∀ v, M.E v M.N → (M.App S d v ↔ ∃ k, M.Enc h.pairTable l v k ∧ M.App t k M.zero) := by
  obtain ⟨l,hl,index⟩ := h.legal_index hd
  refine ⟨l,hl,index,?_⟩
  intro v hv
  constructor
  · intro answer
    obtain ⟨k,_,ek,_⟩ := h.pair_table_total hl hv
    exact ⟨k,ek,(ht.2.2 _ _ _ _ index ek).mpr answer⟩
  · rintro ⟨k,ek,z⟩
    exact (ht.2.2 _ _ _ _ index ek).mp z

theorem strategy_tape (ht : h.StrategyTape b S t) :
    ∀ {r o n c w v j l k}, M.E r h.reals → M.E o h.reals → M.E n M.N →
      h.Hist r o n c → M.App o n w → M.Decide b S o r n v →
      M.Enc h.pairTable n c j → M.Enc h.pairTable j w l →
      M.Enc h.pairTable l v k → M.App t k M.zero := by
  rintro r o n c w v j l k hr ho hn hist ow ⟨p,q,w',hp,hq,ow',sv⟩ ej el ek
  obtain rfl := h.app_unique (h.space_iff.mp ho) ow ow'
  have index : h.PosIndex b l (M.Pos b p q w) :=
    ⟨j,w,n,c,p,q,el,ej,h.pref_fun hn hr hp,h.pref_fun hn ho hq,rfl,h.hist_restrict hist hp hq⟩
  exact (ht.2.2 _ _ _ _ index ek).mpr sv

end IU872.ZF.Ops.Model
