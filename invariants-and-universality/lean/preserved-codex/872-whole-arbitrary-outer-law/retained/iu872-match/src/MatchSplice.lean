import DyadicAE
import Statement872
import JoinCone

/-!
The graph in the converse direction. The degree join is assembled by
separation using arbitrary representatives. Both independence of the
representative and absorption of the input parameter follow from actual
reductions for interleavings in the structure.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {D q L I J a b E K e S r : V}
set_option maxHeartbeats 2000000

private theorem match_join_congr (d : h.Degrees D q L)
    {x y z u t w p v : V} (hx : M.E x h.tape)
    (qy : M.App q y u) (qz : M.App q z u)
    (ft : M.Flattens x y t) (fw : M.Flattens x z w)
    (qt : M.App q t p) (qw : M.App q w v) : p = v := by
  have hy := (h.app_mem d.cover.1 qy).1
  have hz := (h.app_mem d.cover.1 qz).1
  have ht := (h.app_mem d.cover.1 qt).1
  have hw := (h.app_mem d.cover.1 qw).1
  obtain ⟨yz,zy⟩ := (d.kernel _ _ _ _ qy qz).mp rfl
  obtain ⟨xt,yt⟩ := h.join_proj hx hy ht ft
  obtain ⟨xw,zw⟩ := h.join_proj hx hz hw fw
  exact (d.kernel _ _ _ _ qt qw).mpr
    ⟨h.join_le hx hy ht ft xw (h.turing_trans yz zw),
     h.join_le hx hz hw fw xt (h.turing_trans zy yt)⟩

/-- An internal function from a tape and a degree to the degree of their
join. Its equation holds for every representative of the second argument. -/
theorem match_join_graph (d : h.Degrees D q L) :
    ∃ g, M.IsFun g (h.prod h.tape D) D ∧
      ∀ x y u v, M.E x h.tape → M.App q y u → M.App g (M.op x u) v →
        ∃ t, M.Flattens x y t ∧ M.App q t v := by
  let P := fun i v => ∃ x u y t, i = M.op x u ∧ M.App q y u ∧
    M.Flattens x y t ∧ M.App q t v
  have dec : M.FO (fun z : V × V => P z.1 z.2) := by
    unfold P
    apply FO.ex
    apply FO.ex
    apply FO.ex
    apply FO.ex
    apply FO.and
    · zf_form
    apply FO.and
    · zf_form
    apply FO.and
    · exact FO.flattens (.prev (.prev (.prev .last))) (.prev .last) .last
    · zf_form
  have tot (i) (hi : M.E i (h.prod h.tape D)) :
      ∃ v, M.E v D ∧ P i v ∧ ∀ w, M.E w D → P i w → w = v := by
    obtain ⟨x,u,hx,hu,rfl⟩ := h.prod_iff.mp hi
    obtain ⟨y,hy,qy⟩ := d.cover.2 _ hu
    obtain ⟨v,hv,⟨t,ft,qt⟩,_⟩ := h.draw_coordinate d.cover hx hy
    refine ⟨v,hv,⟨x,u,y,t,rfl,qy,ft,qt⟩,?_⟩
    rintro w _ ⟨x',u',z,t',eq,qz,ft',qt'⟩
    obtain ⟨ex,eu⟩ := h.op_inj.mp eq
    subst x' u'
    exact h.match_join_congr d hx qz qy ft' ft qt' qt
  obtain ⟨g,fg,eg⟩ := h.function _ _ _ dec tot
  refine ⟨g,fg,?_⟩
  intro x y u v hx qy gv
  obtain ⟨_,_,x',u',z,t,eq,qz,ft,qt⟩ := (eg _ _).mp gv
  obtain ⟨ex,eu⟩ := h.op_inj.mp eq
  subst x' u'
  obtain ⟨w,hw,fw⟩ := h.join_tapes hx (h.app_mem d.cover.1 qy).1
  obtain ⟨p,_,qw,_⟩ := d.cover.1.2 _ hw
  exact ⟨w,fw,h.match_join_congr d hx qy qz fw ft qw qt ▸ qw⟩

/-- If x is below y, then joining y with the degree of (x,z) gives
exactly the degree of (y,z). -/
theorem match_join_absorb (d : h.Degrees D q L)
    {x y z u t w v : V} (hx : M.E x h.tape) (hy : M.E y h.tape)
    (hz : M.E z h.tape) (xy : h.TuringLe x y)
    (ft : M.Flattens x z t) (qt : M.App q t u)
    (fw : M.Flattens y t w) (qw : M.App q w v) :
    ∃ p, M.Flattens y z p ∧ M.App q p v := by
  have ht := (h.app_mem d.cover.1 qt).1
  have hw := (h.app_mem d.cover.1 qw).1
  obtain ⟨p,hp,fp⟩ := h.join_tapes hy hz
  obtain ⟨l,_,qp,_⟩ := d.cover.1.2 _ hp
  obtain ⟨yp,zp⟩ := h.join_proj hy hz hp fp
  obtain ⟨yw,tw⟩ := h.join_proj hy ht hw fw
  have zt := (h.join_proj hx hz ht ft).2
  have tp := h.join_le hx hz ht ft (h.turing_trans xy yp) zp
  have wp := h.join_le hy ht hw fw yp tp
  have pw := h.join_le hy hz hp fp yw (h.turing_trans zt tw)
  have eq := (d.kernel _ _ _ _ qp qw).mpr ⟨pw,wp⟩
  exact ⟨p,fp,eq ▸ qp⟩

private def MatchEntry (M : Ops V) (e b g c x j v : V) : Prop :=
  M.App c j v ∨ ∃ i m u, M.App e j i ∧ M.App b j m ∧ M.App x i u ∧ M.App g (M.op m u) v

/-- Each row is obtained by one first-order function construction, including
when one or both blocks are empty. -/
private theorem match_row {c x g : V}
    (diff : M.Diff J E K) (ie : M.Injects e K I) (fb : M.IsFun b J h.tape)
    (fg : M.IsFun g (h.prod h.tape D) D) (fc : M.IsFun c E D) (fx : M.IsFun x I D) :
    ∃ y, M.IsFun y J D ∧ (∀ j v, M.App y j v → MatchEntry M e b g c x j v) ∧
      ∀ y', M.IsFun y' J D → (∀ j v, M.App y' j v → MatchEntry M e b g c x j v) →
        y' = y := by
  have tot (j) (hj : M.E j J) :
      ∃ v, M.E v D ∧ MatchEntry M e b g c x j v ∧
        ∀ w, M.E w D → MatchEntry M e b g c x j w → w = v := by
    by_cases je : M.E j E
    · obtain ⟨v,hv,cv,un⟩ := fc.2 _ je
      refine ⟨v,hv,.inl cv,?_⟩
      rintro w _ (cw|⟨i,_,_,ji,_⟩)
      · exact un _ cw
      · exact (((diff _).mp (h.app_mem ie.1 ji).1).2 je).elim
    · obtain ⟨i,hi,ji,ui⟩ := ie.1.2 _ ((diff _).mpr ⟨hj,je⟩)
      obtain ⟨m,hm,jm,um⟩ := fb.2 _ hj
      obtain ⟨u,hu,iu,uu⟩ := fx.2 _ hi
      obtain ⟨v,hv,gv,uv⟩ := fg.2 _ (h.op_mem.mpr ⟨hm,hu⟩)
      refine ⟨v,hv,.inr ⟨i,m,u,ji,jm,iu,gv⟩,?_⟩
      rintro w _ (cw|⟨i',m',u',ji',jm',iu',gw⟩)
      · exact (je (h.app_mem fc cw).1).elim
      · rw [ui _ ji'] at iu'
        rw [um _ jm',uu _ iu'] at gw
        exact uv _ gw
  obtain ⟨y,fy,ey⟩ := h.function _ _ _ (by unfold MatchEntry; zf_form) tot
  refine ⟨y,fy,fun _ _ av => ((ey _ _).mp av).2.2,?_⟩
  intro y' fy' ey'
  exact h.fun_ext fy' fy fun _ hj _ av =>
    (ey _ _).mpr ⟨hj,(h.app_mem fy' av).2,ey' _ _ av⟩

/-- The old block is the entire tuple r(s). At all remaining positions
the output is the join of b(j) with the input degree at e(j). -/
theorem match_splice {g : V}
    (sub : M.Sub E J) (diff : M.Diff J E K) (ie : M.Injects e K I) (fb : M.IsFun b J h.tape)
    (fg : M.IsFun g (h.prod h.tape D) D) (fr : M.IsFun r S (h.space E D)) :
    ∃ f, M.IsFun f (h.prod S (h.space I D)) (h.space J D) ∧
      ∀ s x y, M.App f (M.op s x) y →
        (∀ c, M.App r s c → M.Restriction y E c) ∧
        ∀ j i m u v, M.App e j i → M.App b j m → M.App x i u → M.App y j v →
          M.App g (M.op m u) v := by
  let R := fun p y => ∃ s x c, p = M.op s x ∧ M.App r s c ∧
    ∀ j v, M.App y j v → MatchEntry M e b g c x j v
  have dec : M.FO (fun z : V × V => R z.1 z.2) := by
    unfold R MatchEntry
    zf_form
  have tot (p) (hp : M.E p (h.prod S (h.space I D))) :
      ∃ y, M.E y (h.space J D) ∧ R p y ∧ ∀ w, M.E w (h.space J D) → R p w → w = y := by
    obtain ⟨s,x,hs,hx,rfl⟩ := h.prod_iff.mp hp
    obtain ⟨c,hc,sc,uc⟩ := fr.2 _ hs
    obtain ⟨y,fy,ey,uy⟩ :=
      h.match_row diff ie fb fg (h.space_iff.mp hc) (h.space_iff.mp hx)
    refine ⟨y,h.space_iff.mpr fy,⟨s,x,c,rfl,sc,ey⟩,?_⟩
    rintro w hw ⟨s',x',c',eq,sc',ew⟩
    obtain ⟨es,ex⟩ := h.op_inj.mp eq
    subst s' x'
    rw [uc _ sc'] at ew
    exact uy _ (h.space_iff.mp hw) ew
  obtain ⟨f,ff,ef⟩ := h.function _ _ _ dec tot
  refine ⟨f,ff,?_⟩
  intro s x y fy
  obtain ⟨hp,hy,s',x',c,eq,sc,ey⟩ := (ef _ _).mp fy
  obtain ⟨es,ex⟩ := h.op_inj.mp eq
  subst s' x'
  have fc := h.space_iff.mp (h.app_mem fr sc).2
  have fx := h.space_iff.mp (h.op_mem.mp hp).2
  have fy' := h.space_iff.mp hy
  have old {j v} (je : M.E j E) (yv : M.App y j v) : M.App c j v := by
    rcases ey _ _ yv with cv|⟨_,_,_,ji,_⟩
    · exact cv
    · exact (((diff _).mp (h.app_mem ie.1 ji).1).2 je).elim
  constructor
  · intro c' sc'
    have ec := h.app_unique fr sc sc'
    subst c'
    intro j v
    constructor
    · intro cv
      have je := (h.app_mem fc cv).1
      have jj := sub _ je
      obtain ⟨w,_,yw,_⟩ := fy'.2 _ jj
      exact ⟨je,h.app_unique fc (old je yw) cv ▸ yw⟩
    · exact fun ⟨je,yv⟩ => old je yv
  · intro j i m u v ji jm iu yv
    rcases ey _ _ yv with cv|⟨i',m',u',ji',jm',iu',gv⟩
    · exact (((diff _).mp (h.app_mem ie.1 ji).1).2 (h.app_mem fc cv).1).elim
    · rw [h.app_unique ie.1 ji' ji] at iu'
      rw [h.app_unique fb jm' jm,h.app_unique fx iu' iu] at gv
      exact gv

/-- No law is assumed for this splice. On a drawn input its fresh
coordinates are draws from the raw, reindexed input tapes. -/
theorem match_splice_draw (d : h.Degrees D q L) (A : h.ArrayData D q I a)
    (B : h.ArrayData D q J b) (sub : M.Sub E J) (diff : M.Diff J E K)
    (ie : M.Injects e K I) (bd : h.Bound a b e) (fr : M.IsFun r S (h.space E D)) :
    ∃ f, M.IsFun f (h.prod S (h.space I D)) (h.space J D) ∧
      ∀ s x y, M.App f (M.op s x) y →
        (∀ c, M.App r s c → M.Restriction y E c) ∧
        ∀ z, M.App A.draw z x → ∀ j i m w v, M.App e j i → M.App b j m →
          M.App z i w → M.App y j v → ∃ p, M.Flattens m w p ∧ M.App q p v := by
  obtain ⟨g,fg,eg⟩ := h.match_join_graph d
  obtain ⟨f,ff,ef⟩ := h.match_splice sub diff ie B.param fg fr
  refine ⟨f,ff,?_⟩
  intro s x y fy
  obtain ⟨old,new⟩ := ef _ _ _ fy
  refine ⟨old,?_⟩
  intro z zx j i m w v ji jm iw jv
  obtain ⟨fz,fx,draw⟩ := (A.draw_iff _ _).mp zx
  have hi := (h.app_mem ie.1 ji).2
  have hm := (h.app_mem B.param jm).2
  have hw := (h.app_mem fz iw).2
  obtain ⟨n,hn,an,_⟩ := A.param.2 _ hi
  obtain ⟨u,_,iu,_⟩ := fx.2 _ hi
  obtain ⟨t,ft,qt⟩ := draw _ hi _ _ _ an iw iu
  obtain ⟨p,fp,qp⟩ := eg _ _ _ _ hm qt (new _ _ _ _ _ ji jm iu jv)
  exact h.match_join_absorb d hn hm hw (bd _ _ _ _ ji an jm) ft qt fp qp

/-- Draw the old tuple from p and place those tapes on E. On the other
coordinates let w read exactly the indicated rows of z. Then the resulting
draw from w agrees with the splice, as an equality of whole tuples. -/
theorem match_splice_coupling {c : V}
    (d : h.Degrees D q L) (A : h.ArrayData D q I a)
    (B : h.ArrayData D q J b) (sub : M.Sub E J) (diff : M.Diff J E K)
    (ie : M.Injects e K I) (bd : h.Bound a b e) (rc : M.Restriction b E c)
    (fr : M.IsFun r S (h.space E D)) :
    ∃ f, M.IsFun f (h.prod S (h.space I D)) (h.space J D) ∧
      ∀ s x y z v p w, M.App f (M.op s x) y → M.App A.draw z x → M.App r s v →
        M.Draws E q c p v → M.IsFun w J h.tape → M.Restriction w E p →
        (∀ j i t, M.App e j i → M.App z i t → M.App w j t) → M.App B.draw w y := by
  obtain ⟨f,ff,ef⟩ := h.match_splice_draw d A B sub diff ie bd fr
  refine ⟨f,ff,?_⟩
  intro s x y z v p w fy zx sv pv fw rp rows
  obtain ⟨old,new⟩ := ef _ _ _ fy
  refine (B.draw_iff _ _).mpr ⟨fw,h.space_iff.mp (h.app_mem ff fy).2,?_⟩
  intro j hj m t u jm jt ju
  by_cases je : M.E j E
  · exact pv j je m t u ((rc _ _).mpr ⟨je,jm⟩) ((rp _ _).mpr ⟨je,jt⟩)
      ((old _ sv _ _).mpr ⟨je,ju⟩)
  · obtain ⟨i,hi,ji,_⟩ := ie.1.2 _ ((diff _).mpr ⟨hj,je⟩)
    obtain ⟨t',_,it,_⟩ := ((A.draw_iff _ _).mp zx).1.2 _ hi
    have et := h.app_unique fw jt (rows _ _ _ ji it)
    subst t'
    exact new _ zx _ _ _ _ _ ji jm it ju

end IU872.ZF.Ops.Model
