import ChartLimit16410

/-! Maximal partial charts and saturation by the actual realized labels. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 48000000
set_option maxRecDepth 17000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {k W F A B X Y d e h p V : M.obj}
variable {T : SignedGroupChart M k} {U : SignedGroupChart M W}

theorem extends_trans {Z t : M.obj} (a : ExtendsGraph M X d Y e) (b : ExtendsGraph M Y e Z t) :
    ExtendsGraph M X d Z t := by
  refine ⟨fun _ h => b.1 _ (a.1 _ h),?_⟩
  intro z
  rw [a.2,b.2]
  exact ⟨fun u => ⟨u.1.1,u.2⟩,fun u => ⟨⟨u.1,over_mono a.1 u.2⟩,u.2⟩⟩

theorem maximal_partial (U : SignedGroupChart M W) (hk : M.Ordinal k) (H : M.Map h U.group.carrier V)
    (first : PartialDiagram U k F h A d) :
    ∃ X t, PartialDiagram U k F h X t ∧
      ∀ Y e, PartialDiagram U k F h Y e → ExtendsGraph M X t Y e → M.sub Y X := by
  obtain ⟨S,r⟩ := partial_set U hk H F
  have state (X t) : M.mem (M.ordered X t) S ↔ PartialDiagram U k F h X t := by
    rw [r]
    refine ⟨?_,fun g => ⟨_,_,rfl,g⟩⟩
    rintro ⟨_,_,eq,i⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj eq
    exact i
  obtain ⟨R,m⟩ := M.relate S S (M.env S)
    (fun s => ∃ X t Y u, s 0 = M.ordered X t ∧ s 1 = M.ordered Y u ∧ M.sub X Y ∧ Slice M X u t)
    (by repeat first | apply dSlice | apply D.sub | apply D.some | apply D.both | apply D.orderedEq)
  change M.Rel S S R (fun x y => ∃ X t Y u, x = M.ordered X t ∧ y = M.ordered Y u ∧
    M.sub X Y ∧ Slice M X u t) at m
  have rel {X Y t u} (x : M.mem (M.ordered X t) S) (y : M.mem (M.ordered Y u) S) :
      M.atPair R (M.ordered X t) (M.ordered Y u) ↔ ExtendsGraph M X t Y u := by
    rw [m.2 _ _ x y]
    refine ⟨?_,fun l => ⟨_,_,_,_,rfl,rfl,l⟩⟩
    rintro ⟨_,_,_,_,eq,eq',sub,cut⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj eq
    obtain ⟨rfl,rfl⟩ := ordered_inj eq'
    exact ⟨sub,cut⟩
  obtain ⟨C,sub,linear,maximal⟩ := internal_maximal_chain M S R
  have pairs (x) (hx : M.mem x C) := (r x).mp (sub x hx)
  have chain : DiagramChain U k F h C := by
    refine ⟨?_,fun _ _ a => (state _ _).mp (sub _ a),?_⟩
    · by_cases ne : C = M.empty
      · have w := maximal _ ((state _ _).mpr first) (fun a ha => (M.laws.empty_spec a (ne ▸ ha)).elim)
        exact ⟨A,d,w⟩
      obtain ⟨x,hx,_⟩ := M.laws.foundation C ne
      obtain ⟨_,_,rfl,_⟩ := pairs x hx
      exact ⟨_,_,hx⟩
    intro X t Y u a b
    have x := sub _ a
    have y := sub _ b
    rcases linear _ _ a b with eq|ab|ba
    · obtain ⟨rfl,rfl⟩ := ordered_inj eq
      have pt := (state _ _).mp x
      obtain ⟨L⟩ := signed_chart_exists X
      have dt := ((raw_chart_iff U L pt.sub).mp pt.chart).1
      exact .inl (slice_of_agree L L (fun _ a => a) dt dt (fun _ _ _ _ _ => Iff.rfl))
    · exact .inl ((rel x y).mp ab)
    exact .inr ((rel y x).mp ba)
  obtain ⟨X,t,u,up⟩ := chain.limit
  refine ⟨_,_,u,?_⟩
  intro Y e y grow
  have mem := (state _ _).mpr y
  have step : M.atPair C Y e := by
    apply maximal _ mem
    intro z hz
    obtain ⟨Z,a,rfl,_⟩ := pairs _ hz
    exact .inl ((rel (sub _ hz) mem).mpr (extends_trans (up _ _ hz) grow))
  exact (up _ _ step).1

theorem full_labels (P : Projection U T p h) (hk : M.Ordinal k)
    (charts : ∀ b, M.mem b F → MetricCuts T.group b) (n : PrefixNodes M k F W)
    (one : M.mem d F) : ∃ t, ExactDomain U.group t ∧ MetricCuts U.group t ∧ Matches U k F h W t := by
  obtain ⟨f,B⟩ := branch_exists n one
  obtain ⟨X,Xr⟩ := image_of_sub B.graph (show M.sub k k from fun _ m => m)
  obtain ⟨_,first,_⟩ := P.branch_partial hk charts one B Xr
  obtain ⟨Y,t,a,maximal⟩ := maximal_partial U hk P.words.2.1.1 first
  have all : W = Y := by
    apply M.laws.ext
    intro w
    refine ⟨?_,a.sub _⟩
    intro hw
    obtain ⟨e,i,he,hi,_,b,rfl,eq,s⟩ := (n _).mp hw
    obtain ⟨g,C⟩ := branch_exists n he
    obtain ⟨Z,z⟩ := image_of_sub C.graph (show M.sub k k from fun _ m => m)
    obtain ⟨_,_,new,ext,incl⟩ := extend_by_branch P hk charts a he C z
    obtain ⟨_,_,rfl,q,v⟩ := C.read _ hi
    rw [slice_unique v s] at q
    exact maximal _ _ new ext _ (incl _ ((z _).mpr ⟨i,hi,(q.trans eq.symm) ▸ (C.graph.2 _ hi).2⟩))
  subst Y
  have pair := (raw_chart_iff U U a.sub).mp a.chart
  exact ⟨_,pair.1,pair.2,a.matchOn⟩
end IU16410.DouchaMixed
