import ChartMaximal16410
import SignedDense16410

/-! A single small signed pseudometric group for every internal
uncountable k under GCH. Repeated requests are covered simultaneously
by their compatible initial diagrams. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
namespace IU16410.DouchaMixed
open FreeWord ZFCModel SINMetric DouchaRoster IU16411
variable {M : ZFCModel.{0}} {k W f h d e t : M.obj}

def EmbedsCuts (G H : GroupCode M) (d e f : M.obj) : Prop :=
  Embedding G H f ∧ ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
    ∀ q : Radius M, q.small d x y ↔ q.small e (M.app f x) (M.app f y)

def Spread (U : GroupCode M) (k d : M.obj) : Prop :=
  ∃ f, M.Map f k U.carrier ∧ ∃ q : Radius M, ∀ i j, M.mem i k → M.mem j k →
    q.small d (M.app f i) (M.app f j) → i = j

theorem atom_injection (T : SignedGroupChart M k) :
    ∃ f, M.Map f k T.group.carrier ∧ M.InjOn f k := by
  obtain ⟨r,p⟩ := M.relate k T.group.carrier (push M.one (M.env M.empty))
    (fun s => ∃ l a, s 1 = M.ordered (s 2) l ∧ a = M.ordered (s 0) (s 3) ∧ M.atPair l (s 3) a)
    (by sets16410)
  change M.Rel k T.group.carrier r (fun i w => LetterWord M i M.empty w) at p
  obtain ⟨f,F,hit⟩ := select p (fun i hi => letter_exists T hi (zero_tag M))
  refine ⟨f,F,?_⟩
  intro i j hi hj eq
  obtain ⟨l,_,a,rfl,lp⟩ := hit i hi
  obtain ⟨s,_,b,rfl,sp⟩ := hit j hj
  have L := (code_read.mp ((T.word_iff _).mp (a ▸ (F.2 _ hi).1))).2.1
  have same := (ordered_inj (a.symm.trans (eq.trans b))).2
  subst s
  exact (ordered_inj ((map_at L lp).symm.trans (map_at L sp))).1

theorem discrete_diagram (T : SignedGroupChart M k) :
    ∃ d, ExactDomain T.group d ∧ MetricCuts T.group d ∧ Spread T.group k d := by
  obtain ⟨d,m⟩ := original_sin_metrization _ _ (discreteSIN T.group)
  obtain ⟨J,a,b⟩ := trim_graph T.group d
  have r := metric_cuts_congr (metric_cuts_of_raw (raw_of_bimetric m).1) b
  obtain ⟨f,F,inj⟩ := atom_injection T
  have inId (z) : M.mem z (M.singleton T.group.id) ↔ z = T.group.id := by
    exact (M.laws.pair_spec _ _ _).trans ⟨fun h => h.elim id id,Or.inl⟩
  have op : M.mem (M.singleton T.group.id) (M.power T.group.carrier) :=
    (M.laws.power_spec _ _).mpr (fun _ hz => ((inId _).mp hz).symm ▸ T.group.unit_mem)
  obtain ⟨q,s⟩ := m.basis _ T.group.unit_mem _ op ((inId _).mpr rfl)
  refine ⟨J,a,r,f,F,q,?_⟩
  intro i j hi hj hit
  have x := (F.2 _ hi).1
  have y := (F.2 _ hj).1
  have w := (m.left _ _ _ (inverse_mem T.group x) x y q).mp ((b _ _ x y q).mp hit)
  have inv : T.group.prod (T.group.inverse (M.app f i)) (M.app f i) = T.group.id :=
    (T.group.inv_law _ x).1
  rw [inv] at w
  have eq := (inId _).mp (s _ (product_mem T.group (inverse_mem T.group x) y) w)
  apply inj i j hi hj
  have c := word_cancel_inverse T.group x y
  rw [eq] at c
  exact (T.group.unit_law _ x).2.symm.trans c

theorem graph_compose {A B C : M.obj} (F : M.Map f A B) (H : M.Map h B C) :
    ∃ g, M.Map g A C ∧ ∀ x, M.mem x A → M.app g x = M.app h (M.app f x) := by
  obtain ⟨r,p⟩ := M.relate A C (push f (M.env h))
    (fun s => ∃ y, M.atPair (s 2) (s 0) y ∧ M.atPair (s 3) y (s 1)) (by sets16410)
  change M.Rel A C r (fun x z => ∃ y, M.atPair f x y ∧ M.atPair h y z) at p
  obtain ⟨g,G,a⟩ := select p (fun x hx => by
    have y := F.2 _ hx
    exact ⟨_,(H.2 _ y.1).1,_,y.2,(H.2 _ y.1).2⟩)
  refine ⟨g,G,?_⟩
  intro x hx
  obtain ⟨_,a,b⟩ := a x hx
  rw [map_at F a,map_at H b]

theorem spread_image {G H : GroupCode M} (P : EmbedsCuts G H d e h) (b : Spread G k d) :
    Spread H k e := by
  obtain ⟨_,F,q,v⟩ := b
  obtain ⟨g,G,r⟩ := graph_compose F P.1.1.1
  refine ⟨g,G,q,?_⟩
  intro i j hi hj s
  rw [r _ hi,r _ hj] at s
  exact v _ _ hi hj ((P.2 _ _ (F.2 _ hi).1 (F.2 _ hj).1 q).mpr s)

theorem universal_signed_diagrams (T : SignedGroupChart M k)
    (gch : M.GCH) (hk : M.InfiniteCard k) (unc : M.mem M.omega k) :
    ∃ W, ∃ U : SignedGroupChart M W, ∃ e, M.AtMost W k ∧ M.AtMost U.group.carrier k ∧
      ExactDomain U.group e ∧ MetricCuts U.group e ∧ Spread U.group k e ∧
      ∀ d, MetricCuts T.group d → ∃ f, EmbedsCuts T.group U.group d e f := by
  obtain ⟨F,W,charts,n,small,branches⟩ := prefix_roster T gch hk unc
  obtain ⟨U⟩ := signed_chart_exists W
  obtain ⟨p,h,P⟩ := common_projection T U n
  obtain ⟨a,u,m,r⟩ := discrete_diagram T
  obtain ⟨e,dom,metric,rule⟩ := full_labels P hk.1.1 (fun b hb => ((charts b).mp hb).2)
    n ((charts a).mpr ⟨u,m⟩)
  have all (d) (D : MetricCuts T.group d) : ∃ f, EmbedsCuts T.group U.group d e f := by
    obtain ⟨t,v,read⟩ := trim_graph T.group d
    have ht := (charts t).mpr ⟨v,metric_cuts_congr D read⟩
    obtain ⟨g,B⟩ := branches _ ht
    obtain ⟨X,xr⟩ := image_of_sub B.graph (show M.sub k k from fun _ b => b)
    obtain ⟨f,E,sec⟩ := P.section_map B xr
    refine ⟨f,E,?_⟩
    intro x y hx hy q
    have xh := (E.1.1.2 _ hx).1
    have yh := (E.1.1.2 _ hy).1
    have ox := (over_iff U U (fun _ m => m) xh).mpr xh
    have oy := (over_iff U U (fun _ m => m) yh).mpr yh
    rw [rule _ _ _ ht B xr _ _ xh yh ox oy (sec _ hx).2 (sec _ hy).2 q,
      (sec _ hx).1,(sec _ hy).1,read _ _ hx hy]
  obtain ⟨_,emb⟩ := all _ m
  exact ⟨W,U,e,small,signed_size U hk small,dom,metric,spread_image emb r,all⟩

theorem universal_dense_signed (gch : M.GCH) (hk : M.InfiniteCard k) (unc : M.mem M.omega k) :
    ∃ T : SignedGroupChart M k, ∃ W, ∃ U : SignedGroupChart M W, ∃ e,
      M.AtMost U.group.carrier k ∧ ExactDomain U.group e ∧ MetricCuts U.group e ∧ Spread U.group k e ∧
      ∀ G : GroupCode M, ∀ t d, BiMetric G t d → WeightLE G t k →
        ∃ S E f, DenseHull.HullSet G t S ∧ M.AtMost S k ∧
          Hom T.group G E ∧ M.Map E T.group.carrier S ∧ M.Onto E T.group.carrier S ∧
          Embedding T.group U.group f ∧ ∀ x y, M.mem x T.group.carrier → M.mem y T.group.carrier →
            (∀ q : Radius M, q.small d (M.app E x) (M.app E y) ↔ q.small e (M.app f x) (M.app f y)) ∧
            ((∀ q : Radius M, q.small e (M.app f x) (M.app f y)) ↔ M.app E x = M.app E y) := by
  obtain ⟨T⟩ := signed_chart_exists k
  obtain ⟨W,U,e,_,b,u,m,sep,all⟩ := universal_signed_diagrams T gch hk unc
  refine ⟨T,W,U,e,b,u,m,sep,?_⟩
  intro G t d D w
  obtain ⟨S,E,a,h,s,g,v,o,_,c,r⟩ := signed_dense_diagram T hk D w
  obtain ⟨f,F,y⟩ := all _ c
  refine ⟨S,E,f,h,s,g,v,o,F,?_⟩
  intro x z hx hz
  obtain ⟨p,q⟩ := r _ _ hx hz
  exact ⟨fun j => (p j).symm.trans (y _ _ hx hz j),
    (forall_congr' (fun j => (y _ _ hx hz j).symm)).trans q⟩
end IU16410.DouchaMixed
