import SharpActualEMSupported
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {J : V.obj → Prop} {A b i : V.obj}

/-- The same cap and family work for every standard finite prefix of
one later sequence. The fixed context uses a single internal omega row. -/
theorem sharp_actual_em_support_family (ord : ∀ r, J r → V.Ordinal r)
    (blocks : longBlocks V J) (ob : V.Ordinal b) (ab : V.sub A b)
    (oi : V.Ordinal i) (L : V.obj) :
    ∃ z : Nat → V.obj, ∃ j U O C E S Y, J j ∧ sharpEMCutFrame V A j U O C E S ∧
      (¬ V.AtMost Y L) ∧
      (∀ x, V.mem x Y → J x ∧ V.mem i x ∧ V.mem b x ∧ V.mem x j ∧
        ∀ m : Nat, sharpEMSupport V J x j (fun l : Fin m => z l.val)) ∧
      ∀ x y, V.mem x Y → V.mem y Y → ∀ m : Nat,
        sharpEMSupportedChange V A b x y (fun l : Fin m => z l.val) U C S := by
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  obtain ⟨δ,od,ctx⟩ := sharp_actual_em_fixed_context G A b L
  obtain ⟨f,_,fm,points,inc⟩ := sharp_actual_em_high_blocks ord blocks oi
    (V.succ δ) b (sharp_em_succ_ordinal od) ob
  let t := V.app f δ
  have last : V.mem δ (V.succ δ) := (V.mem_succ _ _).mpr (.inr rfl)
  have lift (r : V.obj) (rd : V.mem r δ) : V.mem r (V.succ δ) := (V.mem_succ _ _).mpr (.inl rd)
  obtain ⟨⟨jt,_⟩,bt⟩ := points _ last
  obtain ⟨p,_,pm,later,incr⟩ := blocks (V.succ V.omega) t
    (sharp_em_succ_ordinal V.omega_ord) (ord _ jt)
  let j := V.app p V.omega
  have cap : V.mem V.omega (V.succ V.omega) := (V.mem_succ _ _).mpr (.inr rfl)
  have ext : V.sub V.omega (V.succ V.omega) := fun _ nw => (V.mem_succ _ _).mpr (.inl nw)
  have below (n : V.obj) (nw : V.mem n V.omega) : V.mem (V.app p n) j :=
    incr _ _ (ext _ nw) cap nw
  obtain ⟨jj,tj⟩ := later _ cap
  have oj := ord _ jj
  have bj := oj.1 _ tj _ bt
  obtain ⟨U,O,C,E,S,cut⟩ := sharp_actual_em_cut_at A oj
  obtain ⟨_,au,ju,_⟩ := sharp_actual_em_history_mark ab oj bj (sharp_actual_em_order_last cut.1.2)
  obtain ⟨X,read⟩ := V.cut t (push δ (V.env f))
    (fun w => ∃ r, V.mem r (w 1) ∧ V.atPair (w 2) r (w 0)) (by int16410)
  change ∀ x, V.mem x X ↔ V.mem x t ∧ ∃ r, V.mem r δ ∧ V.atPair f r x at read
  have xu : V.sub X U := fun _ xx => ju _ (oj.1 _ tj _ ((read _).mp xx).1)
  have big : V.AtMost δ X := by
    obtain ⟨R,rel⟩ := V.relate δ X (V.env f) (fun w => V.atPair (w 2) (w 0) (w 1)) (by int16410)
    change V.Rel δ X R (V.atPair f) at rel
    apply disjoint_codes rel
    · intro r rd
      have edge := (fm.2 _ (lift _ rd)).2
      exact ⟨_,(read _).mpr ⟨inc _ _ (lift _ rd) last rd,r,rd,edge⟩,edge⟩
    intro r u x rd ud _ rx ux
    have eq := (map_at fm rx).trans (map_at fm ux).symm
    rcases od.2.2 _ _ rd ud with e|ru|ur
    · exact e
    · exact (IU16410.not_self V _ (eq ▸ inc _ _ (lift _ rd) (lift _ ud) ru)).elim
    · exact (IU16410.not_self V _ (eq ▸ inc _ _ (lift _ ud) (lift _ rd) ur)).elim
  obtain ⟨s,sm,rs⟩ := sharp_restrict_assignment pm ext
  have same (n : V.obj) (nw : V.mem n V.omega) : V.app s n = V.app p n :=
    map_at sm ((rs _ _ nw).mp (pm.2 _ (ext _ nw)).2)
  have su : V.Map s V.omega U := by
    refine ⟨sm.1,fun n nw => ⟨?_,(sm.2 _ nw).2⟩⟩
    rw [same _ nw]
    exact ju _ (below _ nw)
  have ew := V.laws.infinity.1.1
  obtain ⟨Y,F,_,yx,large,_,_,rows,agree⟩ :=
    ctx j U O C E S cut au (ju _ bj) V.omega V.empty s X (fun _ h => h) ew su xu big
  let pos := fun l : Nat => sharpTag V (l+1)
  let z := fun l : Nat => V.app p (pos l)
  have pw (l : Nat) : V.mem (pos l) V.omega := emCompiler_sharp_tag_natural V (l+1)
  have keep (x : V.obj) (xy : V.mem x Y) (l : Nat) : V.app (V.app F x) (pos l) = z l := by
    have ep : V.mem V.empty (pos l) := emCompiler_sharp_tag_lt V 0 (l+1) (Nat.zero_lt_succ _)
    have ne : pos l ≠ V.empty := fun e => IU16410.not_self V _ (e ▸ ep)
    exact ((rows _ (yx _ xy)).2.2 _ (pw l) ne).trans (same _ (pw l))
  refine ⟨z,j,U,O,C,E,S,Y,jj,cut,large,fun x xy => ?_,fun x y xy yy m a d am dm vary => ?_⟩
  · obtain ⟨xt,r,rd,rx⟩ := (read _).mp (yx _ xy)
    obtain ⟨⟨jx,ix⟩,bx⟩ := points _ (lift _ rd)
    refine ⟨map_at fm rx ▸ jx,map_at fm rx ▸ ix,map_at fm rx ▸ bx,oj.1 _ tj _ xt,
      fun m => ⟨fun l => ?_,fun l k lk => ?_⟩⟩
    · obtain ⟨jz,tz⟩ := later _ (ext _ (pw l.val))
      exact ⟨jz,(ord _ jz).1 _ tz _ xt,below _ (pw l.val)⟩
    · exact incr _ _ (ext _ (pw l.val)) (ext _ (pw k.val))
        (emCompiler_sharp_tag_lt V _ _ (Nat.succ_lt_succ lk))
  refine (agree x y xy yy).1 a d am dm ?_
  intro h hw
  rcases vary _ hw with ⟨eq,ha|hb|⟨l,hz⟩⟩|⟨ax,dy⟩
  · exact .inl ⟨eq,.inl ha⟩
  · exact .inl ⟨eq,.inr hb⟩
  · exact .inr ⟨_,pw l.val,(keep _ xy _).trans hz.symm,(keep _ yy _).trans (hz.symm.trans eq)⟩
  exact .inr ⟨_,ew,(rows _ (yx _ xy)).2.1.trans ax.symm,(rows _ (yx _ yy)).2.1.trans dy.symm⟩

theorem sharp_actual_em_support_collision (ord : ∀ r, J r → V.Ordinal r)
    (blocks : longBlocks V J) (ob : V.Ordinal b) (ab : V.sub A b)
    (oi : V.Ordinal i) (m : Nat) :
    ∃ x y, ∃ z : Fin m → V.obj, ∃ j U O C E S,
      J x ∧ J y ∧ J j ∧ V.mem i x ∧ V.mem b x ∧ V.mem x y ∧ V.mem y j ∧
      sharpEMSupport V J y j z ∧ sharpEMCutFrame V A j U O C E S ∧
      sharpEMSupportedChange V A b x y z U C S := by
  obtain ⟨z,j,U,O,C,E,S,Y,jj,cut,large,points,agree⟩ :=
    sharp_actual_em_support_family ord blocks ob ab oi V.omega
  have pair : ∃ x y, V.mem x Y ∧ V.mem y Y ∧ V.mem x y := by
    apply Classical.byContradiction
    intro none
    apply large
    obtain ⟨R,rel⟩ := V.relate Y V.omega (V.env V.empty) (fun w => w 1 = w 2) (by int16410)
    apply disjoint_codes rel (fun _ _ => ⟨_,V.laws.infinity.1.1,rfl⟩)
    intro x y _ xx yy _ _ _
    rcases (ord _ jj).2.2 x y (points _ xx).2.2.2.1 (points _ yy).2.2.2.1 with e|xy|yx
    · exact e
    · exact (none ⟨x,y,xx,yy,xy⟩).elim
    · exact (none ⟨y,x,yy,xx,yx⟩).elim
  obtain ⟨x,y,xx,yy,xy⟩ := pair
  obtain ⟨jx,ix,bx,_⟩ := points _ xx
  obtain ⟨jy,_,_,yj,support⟩ := points _ yy
  exact ⟨x,y,_,j,U,O,C,E,S,jx,jy,jj,ix,bx,xy,yj,support m,cut,agree _ _ xx yy m⟩

end IU13B2.Dyadic.InternalTree.Loom
