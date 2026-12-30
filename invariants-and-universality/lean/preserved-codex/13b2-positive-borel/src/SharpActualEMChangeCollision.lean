import SharpActualEMFixedContext
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- The only moving entry changes from x to y. All occurrences of the
mark and all entries below b can be retained in the internal assignments. -/
def sharpEMChange (V : ZFCModel.{0}) (A b x y U C S : V.obj) : Prop :=
  ∀ a d, V.Map a V.omega U → V.Map d V.omega U →
    (∀ h, V.mem h V.omega →
      (V.app a h = V.app d h ∧ (V.app a h = A ∨ V.mem (V.app a h) b)) ∨
      (V.app a h = x ∧ V.app d h = y)) →
    ∀ c, V.mem c C → (V.atPair S c a ↔ V.atPair S c d)

variable {V : ZFCModel.{0}} {J : V.obj → Prop} {A b i : V.obj}

/-- The final entry of the block supplies the cap. The preceding entries
give an internal set without separating on J. A single subfamily works
at the resulting cut for every internal code and assignment. -/
theorem sharp_actual_em_change_family (ord : ∀ r, J r → V.Ordinal r)
    (blocks : longBlocks V J) (ob : V.Ordinal b) (ab : V.sub A b)
    (oi : V.Ordinal i) (L : V.obj) :
    ∃ j U O C E S Y, J j ∧ sharpEMCutFrame V A j U O C E S ∧ (¬ V.AtMost Y L) ∧
      (∀ x, V.mem x Y → J x ∧ V.mem i x ∧ V.mem b x ∧ V.mem x j) ∧
      ∀ x y, V.mem x Y → V.mem y Y → sharpEMChange V A b x y U C S := by
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  obtain ⟨δ,od,ctx⟩ := sharp_actual_em_fixed_context G A b L
  obtain ⟨f,_,fm,points,inc⟩ := sharp_actual_em_high_blocks ord blocks oi
    (V.succ δ) b (sharp_em_succ_ordinal od) ob
  let j := V.app f δ
  have last : V.mem δ (V.succ δ) := (V.mem_succ _ _).mpr (.inr rfl)
  have lift (r : V.obj) (rd : V.mem r δ) : V.mem r (V.succ δ) := (V.mem_succ _ _).mpr (.inl rd)
  obtain ⟨⟨jj,_⟩,bj⟩ := points _ last
  have oj := ord _ jj
  obtain ⟨U,O,C,E,S,cut⟩ := sharp_actual_em_cut_at A oj
  obtain ⟨_,au,ju,_⟩ := sharp_actual_em_history_mark ab oj bj (sharp_actual_em_order_last cut.1.2)
  obtain ⟨X,read⟩ := V.cut j (push δ (V.env f))
    (fun w => ∃ r, V.mem r (w 1) ∧ V.atPair (w 2) r (w 0)) (by int16410)
  change ∀ x, V.mem x X ↔ V.mem x j ∧ ∃ r, V.mem r δ ∧ V.atPair f r x at read
  have xu : V.sub X U := fun _ xx => ju _ ((read _).mp xx).1
  have big : V.AtMost δ X := by
    obtain ⟨R,rel⟩ := V.relate δ X (V.env f) (fun w => V.atPair (w 2) (w 0) (w 1)) (by int16410)
    change V.Rel δ X R (V.atPair f) at rel
    apply disjoint_codes rel
    · intro r rd
      have edge := (fm.2 _ (lift _ rd)).2
      exact ⟨_,(read _).mpr ⟨inc _ _ (lift _ rd) last rd,r,rd,edge⟩,edge⟩
    intro r t x rd td _ rx tx
    have eq := (map_at fm rx).trans (map_at fm tx).symm
    rcases od.2.2 _ _ rd td with e|rt|tr
    · exact e
    · exact (IU16410.not_self V _ (eq ▸ inc _ _ (lift _ rd) (lift _ td) rt)).elim
    · exact (IU16410.not_self V _ (eq ▸ inc _ _ (lift _ td) (lift _ rd) tr)).elim
  let one := V.succ V.empty
  have ow : V.mem one V.omega := V.laws.infinity.1.2 _ V.laws.infinity.1.1
  have zo : V.mem V.empty one := (V.mem_succ _ _).mpr (.inr rfl)
  obtain ⟨s,sr⟩ := V.relate one U (V.env A) (fun w => w 1 = w 2) (by int16410)
  have sm := (sr.map (fun _ _ => ⟨A,au,rfl,fun _ _ h => h⟩)).1
  obtain ⟨Y,F,_,yx,large,_,_,rows,agree⟩ :=
    ctx j U O C E S cut au (ju _ bj) one V.empty s X (V.omega_ord.1 _ ow) zo sm xu big
  refine ⟨j,U,O,C,E,S,Y,jj,cut,large,fun x xy => ?_,fun x y xy yy a d am dm vary => ?_⟩
  · obtain ⟨xj,r,rd,rx⟩ := (read _).mp (yx _ xy)
    obtain ⟨⟨jx,ix⟩,bx⟩ := points _ (lift _ rd)
    exact ⟨map_at fm rx ▸ jx,map_at fm rx ▸ ix,map_at fm rx ▸ bx,xj⟩
  refine (agree x y xy yy).1 a d am dm ?_
  intro h hw
  rcases vary _ hw with fixed|⟨ax,dy⟩
  · exact .inl fixed
  exact .inr ⟨V.empty,zo,(rows _ (yx _ xy)).2.1.trans ax.symm,(rows _ (yx _ yy)).2.1.trans dy.symm⟩

theorem sharp_actual_em_change_collision (ord : ∀ r, J r → V.Ordinal r)
    (blocks : longBlocks V J) (ob : V.Ordinal b) (ab : V.sub A b) (oi : V.Ordinal i) :
    ∃ x y j U O C E S, J x ∧ J y ∧ J j ∧ V.mem i x ∧ V.mem b x ∧ V.mem x y ∧
      V.mem y j ∧ sharpEMCutFrame V A j U O C E S ∧ sharpEMChange V A b x y U C S := by
  obtain ⟨j,U,O,C,E,S,Y,jj,cut,large,points,agree⟩ :=
    sharp_actual_em_change_family ord blocks ob ab oi V.omega
  have pair : ∃ x y, V.mem x Y ∧ V.mem y Y ∧ V.mem x y := by
    apply Classical.byContradiction
    intro none
    apply large
    obtain ⟨R,rel⟩ := V.relate Y V.omega (V.env V.empty) (fun w => w 1 = w 2) (by int16410)
    apply disjoint_codes rel (fun _ _ => ⟨_,V.laws.infinity.1.1,rfl⟩)
    intro x y _ xx yy _ _ _
    rcases (ord _ jj).2.2 x y (points _ xx).2.2.2 (points _ yy).2.2.2 with e|xy|yx
    · exact e
    · exact (none ⟨x,y,xx,yy,xy⟩).elim
    · exact (none ⟨y,x,yy,xx,yx⟩).elim
  obtain ⟨x,y,xx,yy,xy⟩ := pair
  obtain ⟨jx,ix,bx,_⟩ := points _ xx
  obtain ⟨jy,_,_,yj⟩ := points _ yy
  exact ⟨x,y,j,U,O,C,E,S,jx,jy,jj,ix,bx,xy,yj,cut,agree _ _ xx yy⟩

end IU13B2.Dyadic.InternalTree.Loom
