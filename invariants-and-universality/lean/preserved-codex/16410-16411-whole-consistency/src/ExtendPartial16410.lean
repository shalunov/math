import PartialCuts16410

/-! Each realized branch admits its projected diagram, and adding one
whole branch to a compatible partial diagram preserves every old test. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 34000000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {k W F X Y Z f g d e h p i x y : M.obj}
variable {T : SignedGroupChart M k} {U : SignedGroupChart M W}

def ExtendsGraph (M : ZFCModel.{0}) (X d Y e : M.obj) : Prop := M.sub X Y ∧ Slice M X e d

theorem slice_of_agree (L : SignedGroupChart M X) (R : SignedGroupChart M Y) (sub : M.sub X Y)
    (dx : ExactDomain L.group d) (ey : ExactDomain R.group e)
    (agree : ∀ a b, M.mem a L.group.carrier → M.mem b L.group.carrier →
      ∀ q : Radius M, q.small e a b ↔ q.small d a b) : ExtendsGraph M X d Y e := by
  have inc := (chart_inc L R sub).1
  refine ⟨sub,?_⟩
  intro z
  constructor
  · intro h
    obtain ⟨_,_,a,b,q,rfl⟩ := dx _ h
    exact ⟨(agree _ _ a b q).mpr h,test_over_iff.mpr
      ⟨(over_iff R L sub (inc _ a)).mpr a,(over_iff R L sub (inc _ b)).mpr b⟩⟩
  rintro ⟨h,r⟩
  obtain ⟨_,_,a,b,q,rfl⟩ := ey _ h
  have k := test_over_iff.mp r
  exact (agree _ _ ((over_iff R L sub a).mp k.1) ((over_iff R L sub b).mp k.2) q).mp h

theorem Projection.branch_partial (P : Projection U T p h) (hk : M.Ordinal k)
    (charts : ∀ b, M.mem b F → MetricCuts T.group b)
    (hd : M.mem d F) (B : Branch M k W d f) (Xr : Image M k f X) :
    ∃ D, PartialDiagram U k F h X D ∧
      ∀ x y, M.mem x U.group.carrier → M.mem y U.group.carrier → Over M X x → Over M X y →
        ∀ q : Radius M, q.small D x y ↔ q.small d (M.app h x) (M.app h y) := by
  obtain ⟨V⟩ := signed_chart_exists X
  have sub := image_sub B.graph Xr
  obtain ⟨J,typed,metric,read⟩ := pull_cuts (charts _ hd) P.words.2.1
  obtain ⟨D,s⟩ := slice_exists M X J
  obtain ⟨m,r⟩ := slice_metric U V sub metric s
  have eq (x y) (hx : M.mem x U.group.carrier) (hy : M.mem y U.group.carrier)
      (ox : Over M X x) (oy : Over M X y) (q : Radius M) :
      q.small D x y ↔ q.small d (M.app h x) (M.app h y) :=
    (r _ _ ((over_iff U V sub hx).mp ox) ((over_iff U V sub hy).mp oy) q).trans (read _ _ hx hy q)
  refine ⟨D,⟨sub,image_closed hk B Xr,(raw_chart_iff U V sub).mpr ⟨slice_domain U V sub typed s,m⟩,?_⟩,eq⟩
  intro e g Y he C Yr x y hx hy ax ay bx by' q
  exact (eq _ _ hx hy ax ay q).trans (P.shared hk B C (charts d hd) (charts e he) Xr Yr hx hy ax ay bx by' q)

theorem union_two (M : ZFCModel.{0}) (X Y : M.obj) :
    ∃ Z, ∀ z, M.mem z Z ↔ M.mem z X ∨ M.mem z Y := by
  refine ⟨M.sUnion (M.pair X Y),?_⟩
  intro z
  rw [M.laws.union_spec]
  constructor
  · rintro ⟨a,h,k⟩
    rcases (M.laws.pair_spec _ _ _).mp h with rfl|rfl
    · exact .inl k
    exact .inr k
  rintro (a|b)
  · exact ⟨X,(M.laws.pair_spec _ _ _).mpr (.inl rfl),a⟩
  exact ⟨Y,(M.laws.pair_spec _ _ _).mpr (.inr rfl),b⟩

theorem extend_by_branch (P : Projection U T p h) (hk : M.Ordinal k)
    (charts : ∀ b, M.mem b F → MetricCuts T.group b)
    (old : PartialDiagram U k F h X d)
    (he : M.mem e F) (B : Branch M k W e f) (Yr : Image M k f Y) :
    ∃ Z c, PartialDiagram U k F h Z c ∧ ExtendsGraph M X d Z c ∧ M.sub Y Z := by
  obtain ⟨t,new,read⟩ := P.branch_partial hk charts he B Yr
  obtain ⟨Z,join⟩ := union_two M X Y
  have sw : M.sub Z W := fun a m => ((join a).mp m).elim (old.sub _) (new.sub _)
  have sx : M.sub X Z := fun _ m => (join _).mpr (.inl m)
  have sy : M.sub Y Z := fun _ m => (join _).mpr (.inr m)
  have closed : ClosedLabels M k W F Z := by
    intro b g hb G i j hi ji h
    exact (join _).mpr (((join _).mp h).imp
      (old.closed _ _ hb G _ _ hi ji) (new.closed _ _ hb G _ _ hi ji))
  obtain ⟨L⟩ := signed_chart_exists X
  obtain ⟨R⟩ := signed_chart_exists Y
  obtain ⟨V⟩ := signed_chart_exists Z
  have iL := (chart_inc L U old.sub).1
  have iR := (chart_inc R U new.sub).1
  obtain ⟨lD,lM⟩ := (raw_chart_iff U L old.sub).mp old.chart
  obtain ⟨_,rM⟩ := (raw_chart_iff U R new.sub).mp new.chart
  have agree (x y) (a : M.mem x L.group.carrier) (u : M.mem x R.group.carrier)
      (b : M.mem y L.group.carrier) (v : M.mem y R.group.carrier) (q : Radius M) :
      q.small d x y ↔ q.small t x y := by
    have xL := (over_iff U L old.sub (iL _ a)).mpr a
    have yL := (over_iff U L old.sub (iL _ b)).mpr b
    have xR := (over_iff U R new.sub (iR _ u)).mpr u
    have yR := (over_iff U R new.sub (iR _ v)).mpr v
    exact (old.matchOn _ _ _ he B Yr _ _ (iL _ a) (iL _ b) xL yL xR yR q).trans
      (read _ _ (iL _ a) (iL _ b) xR yR q).symm
  obtain ⟨c,cd,cm,l,r⟩ := signed_amalgam L R V join lM rM agree
  refine ⟨Z,c,⟨sw,closed,(raw_chart_iff U V sw).mpr ⟨cd,cm⟩,?_⟩,slice_of_agree L V sx lD cd l,sy⟩
  intro b g A hb G a x y hx hy zx zy ax ay q
  rcases branch_in_union U hk old.closed new.closed join G hb a hx hy ax ay zx zy with ⟨u,v⟩|⟨u,v⟩
  · exact (l _ _ ((over_iff U L old.sub hx).mp u) ((over_iff U L old.sub hy).mp v) q).trans
      (old.matchOn _ _ _ hb G a _ _ hx hy u v ax ay q)
  exact (r _ _ ((over_iff U R new.sub hx).mp u) ((over_iff U R new.sub hy).mp v) q).trans
    (new.matchOn _ _ _ hb G a _ _ hx hy u v ax ay q)
end IU16410.DouchaMixed
