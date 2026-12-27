import UseTrack
import UseSeek

/-! At a common length, the votes can be evaluated on finite names.
The quantifier over a completion just specifies which oracle bits the
name records. A name for any one completion works for all of them. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 6000000
variable {v c F O i b n d m k y z s : V}

theorem bcode_same {q : V} (code : h.BCode q y m s) (same : M.Same m y z) :
    h.BCode q z m s := by
  refine ⟨code.1,code.2.1,?_⟩
  intro j w hj hw
  rw [code.2.2 _ _ hj hw]
  exact and_congr_right fun e => same _ e _

/-- Every sufficiently long name along the successful closed set
issues the prescribed bit. Compactness is internal to the model. -/
theorem bounded_level (hc : M.E c h.tape) (u : h.UFamily F)
    (pos : h.CoinPositive O)
    (hit : ∀ x, M.E x h.tape → ¬ M.E x O →
      ∃ y, M.E y h.tape ∧ M.Flattens v x y ∧ M.App F y c)
    (r : h.BR v) (tr : ∀ y f, M.App F y f → h.BTrack (BR.read h v).g y f r.g)
    (ib : M.App c i b) :
    ∃ k, M.E k M.N ∧ ∀ m, M.E m M.N → M.Sub k m →
      ∀ x y s, M.E x h.tape → ¬ M.E x O → M.E y h.tape → M.Flattens v x y →
        h.BCode (BR.read h v).g y m s → h.BHit r.g s i b := by
  obtain ⟨hi,hb⟩ := h.app_mem (h.space_iff.mp (h.tape_sub _ hc)) ib
  apply Classical.byContradiction
  intro no
  obtain ⟨G,_,eg⟩ := h.graph h.tape h.tape (fun x y => M.Flattens v x y)
    (FO.flattens .c (.prev .root) .last)
  let p := fun k x => ¬ M.E x O ∧ ∃ m y s, M.E m M.N ∧ M.Sub k m ∧
    M.App G x y ∧ h.BCode (BR.read h v).g y m s ∧ ¬ h.BHit r.g s i b
  obtain ⟨D,_,ed⟩ := h.graph M.N h.tape p (by unfold p BCode BHit Enc Sub; zf_form)
  have often (l) (hl : M.E l M.N) : ∃ x, M.App D l x := by
    apply Classical.byContradiction
    intro fail
    apply no
    refine ⟨l,hl,?_⟩
    intro m hm lm x y s hx xo hy j code
    apply Classical.byContradiction
    intro bad
    exact fail ⟨x,(ed _ _).mpr ⟨hl,hx,xo,m,y,s,hm,lm,(eg _ _).mpr ⟨hx,hy,j⟩,code,bad⟩⟩
  obtain ⟨x,hx,late⟩ := h.dyadic_compact_tape D (fun _ _ a => ((ed _ _).mp a).2.1) often
  have out : ¬ M.E x O := by
    intro xo
    obtain ⟨l,a,hl,fa,ax,unit⟩ := pos.2.1 _ xo
    obtain ⟨m,t,_,_,dt,same⟩ := late _ hl _ hl
    obtain ⟨_,ht,to',_⟩ := (ed _ _).mp dt
    apply to'
    apply unit _ ht
    intro e he
    obtain ⟨j,w,hj,_,rfl⟩ := fa.1 _ he
    exact (same j hj w).mp (ax _ he)
  obtain ⟨y,hy,flat,yc⟩ := hit _ hx out
  obtain ⟨l,hl,ok⟩ := (tr _ _ yc i b hi hb).2 ib
  obtain ⟨a,ca⟩ := h.bcode_exists v hy hl
  have output := ok _ _ ca (fun _ e => e)
  obtain ⟨k,t,_,lk,dt,same⟩ := late _ hl _ hl
  obtain ⟨_,_,_,m,z,s,_,km,tz,cs,bad⟩ := (ed _ _).mp dt
  obtain ⟨_,hz,j⟩ := (eg _ _).mp tz
  obtain ⟨f,_,zf,_⟩ := u.1.2 _ hz
  have keep := (tr _ _ zf i b hi hb).1 _ _ (h.bcode_same ca (h.use_same_join hl flat j same)) output
  exact bad (keep.2 _ _ cs (fun _ e => km _ (lk _ e)))

def FiniteVote (v r n d i b : V) :=
  M.E i M.N ∧ M.E b M.N ∧ ∃ m H B, M.E m M.N ∧ M.Sub n m ∧
    (∀ a, M.E a H ↔ M.IsFun a m M.two ∧ M.Sub d a) ∧ M.Sub B H ∧
    ¬ M.DPrice (M.succ M.zero) B H ∧ ∀ a, M.E a B →
      ∃ x y s, M.E x h.tape ∧ M.Sub a x ∧ M.E y h.tape ∧ M.Flattens v x y ∧
        h.BCode (BR.read h v).g y m s ∧ h.BHit r s i b

theorem finite_vote_iff (hc : M.E c h.tape) (u : h.UFamily F)
    (pos : h.CoinPositive O)
    (hit : ∀ x, M.E x h.tape → ¬ M.E x O →
      ∃ y, M.E y h.tape ∧ M.Flattens v x y ∧ M.App F y c)
    (r : h.BR v) (tr : ∀ y f, M.App F y f → h.BTrack (BR.read h v).g y f r.g) :
    ∃ n d, M.E n M.N ∧ M.IsFun d n M.two ∧
      ∀ i b, M.App c i b ↔ h.FiniteVote v r.g n d i b := by
  obtain ⟨n,d,hn,fd,large⟩ := h.coin_cylinder pos
  refine ⟨n,d,hn,fd,?_⟩
  intro i b
  constructor
  · intro ib
    obtain ⟨l,hl,ok⟩ := h.bounded_level hc u pos hit r tr ib
    obtain ⟨hi,hb⟩ := h.app_mem (h.space_iff.mp (h.tape_sub _ hc)) ib
    obtain ⟨m,hm,nm,lm⟩ := h.take_max hn hl
    obtain ⟨H,eh⟩ := h.sep (h.space m M.two) (fun a => M.Sub d a) (by unfold Sub; zf_form)
    have bank (a) : M.E a H ↔ M.IsFun a m M.two ∧ M.Sub d a :=
      (eh _).trans (and_congr h.space_iff Iff.rfl)
    obtain ⟨B,eb⟩ := h.sep H (fun a => ∃ t, M.E t h.tape ∧ M.Sub a t ∧ ¬ M.E t O)
      (by unfold Sub; zf_form)
    refine ⟨hi,hb,m,H,B,hm,nm,bank,fun _ e => ((eb _).mp e).1,large _ hm nm _ _ bank eb,?_⟩
    intro a ha
    obtain ⟨ah,t,ht,at',to'⟩ := (eb _).mp ha
    obtain ⟨y,hy,ty,_⟩ := hit _ ht to'
    obtain ⟨s,cs⟩ := h.bcode_exists v hy hm
    exact ⟨t,y,s,ht,at',hy,ty,cs,ok m hm lm t y s ht to' hy ty cs⟩
  · rintro ⟨hi,hb,m,H,B,hm,nm,bank,sb,bb,good⟩
    obtain ⟨C,ec⟩ := h.sep H (fun a => ∃ t, M.E t h.tape ∧ M.Sub a t ∧ ¬ M.E t O)
      (by unfold Sub; zf_form)
    have dh := h.df_sub (h.df_space (h.df_nat hm)) (show M.Sub H (h.space m M.two)
      from fun _ e => h.space_iff.mpr ((bank _).mp e).1)
    obtain ⟨a,ab,ac⟩ := h.vote_meet dh sb (fun _ e => ((ec _).mp e).1) bb
      (large _ hm nm _ _ bank ec)
    obtain ⟨_,t,ht,at',to'⟩ := (ec _).mp ac
    obtain ⟨y,hy,ty,yc⟩ := hit _ ht to'
    obtain ⟨x,z,s,hx,ax,_,j,code,res⟩ := good a ab
    have same := h.use_same_join hm j ty (h.use_prefix_same hx ht ((bank _).mp (sb _ ab)).1 ax at')
    exact ((tr _ _ yc i b hi hb).1 _ _ (h.bcode_same code same) res).1


/-- The remaining arithmetic obstacle has no quantified program family,
degree law, closed set or exceptional measure premise. -/
def BallotFailure :=
  ∃ v c n d, M.E v h.tape ∧ M.E c h.tape ∧ M.E n M.N ∧ M.IsFun d n M.two ∧
    ¬ h.TuringLe c v ∧ ∃ r : h.BR v,
    (∀ i b, M.App c i b ↔ h.FiniteVote v r.g n d i b) ∧
    ¬ ∃ w : h.BR v, ∀ i b, h.FiniteVote v r.g n d i b ↔ ∃ m, h.BHit w.g i m b

theorem ballot_failure (fail : h.UseClosedFailure) : h.BallotFailure := by
  obtain ⟨v,c,F,O,hv,hc,u,no,pos,hit⟩ := fail
  obtain ⟨r,tr⟩ := h.bounded_program hv u
  obtain ⟨n,d,hn,fd,eq⟩ := h.finite_vote_iff hc u.1 pos hit r tr
  refine ⟨v,c,n,d,hv,hc,hn,fd,no,r,eq,?_⟩
  rintro ⟨w,e⟩
  exact no (h.seek_tape hc w (fun i b => (eq i b).trans (e i b)))

end IU872.ZF.Ops.Model

