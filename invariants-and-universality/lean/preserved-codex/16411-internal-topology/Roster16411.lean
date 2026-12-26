import Density16411

/-! Internal selection of the coded quotients. Only group codes must be
in the list. Every code comes with a scale and a quotient presentation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
namespace IU16411.Top
open IU16410 ZFCModel
universe u
variable {M : ZFCModel.{u}} {G : GroupCode M} {s A f : M.obj}

structure Steps (G : GroupCode M) (s A f : M.obj) : Prop where
  top : HausdorffSIN G s
  members : ∀ V, M.mem V A ↔ M.mem V s ∧ M.mem G.id V ∧ Stable M G.carrier G.mul G.inv V
  graph : M.Map f A A
  step : ∀ V, M.mem V A → ∀ x y, M.mem x (M.app f V) → M.mem y (M.app f V) →
    M.mem (G.prod x y) V

theorem steps (h : HausdorffSIN G s) : ∃ A f, Steps G s A f := by
  obtain ⟨A,a⟩ := M.cut s (push G.id (push G.carrier (push G.mul (M.env G.inv))))
    (fun z => M.mem (z 1) (z 0) ∧ Stable M (z 2) (z 3) (z 4) (z 0))
    (by unfold Stable Mult; sets16410)
  change ∀ V, M.mem V A ↔ M.mem V s ∧ M.mem G.id V ∧ Stable M G.carrier G.mul G.inv V at a
  obtain ⟨r,p⟩ := M.relate A A (M.env G.mul)
    (fun z => ∀ x y w, M.mem x (z 1) → M.mem y (z 1) → Mult M (z 2) x y w → M.mem w (z 0))
    (by unfold Mult; sets16410)
  change M.Rel A A r (fun V U => ∀ x y w, M.mem x U → M.mem y U → Mult M G.mul x y w → M.mem w V) at p
  have tot (V) (v : M.mem V A) : ∃ U, M.mem U A ∧
      ∀ x y w, M.mem x U → M.mem y U → Mult M G.mul x y w → M.mem w V := by
    obtain ⟨o,e,_⟩ := (a V).mp v
    obtain ⟨D,E,l,j,d,g,c⟩ := h.mul _ _ G.unit_mem G.unit_mem V o
      (by rw [GroupCode.prod,(G.unit_law _ G.unit_mem).1]; exact e)
    obtain ⟨Z,z,k⟩ := meet_open h.toGroupTopology l j
    obtain ⟨U,u,b,t,i⟩ := h.sin _ z ((k _).mpr ⟨d,g⟩)
    refine ⟨U,(a U).mpr ⟨u,b,(stable (G := G) (h.subsets _ u)).mpr i⟩,?_⟩
    intro x y w hx hy e
    rw [(mult G (h.subsets _ u _ hx) (h.subsets _ u _ hy)).mp e]
    exact c x y ((k _).mp (t _ hx)).1 ((k _).mp (t _ hy)).2
  obtain ⟨f,hf,k⟩ := ZFCModel.select p tot
  refine ⟨A,f,h,a,hf,?_⟩
  intro V v x y hx hy
  have r := h.subsets _ ((a _).mp (hf.2 _ v).1).1
  exact k V v _ _ _ hx hy ((mult G (r _ hx) (r _ hy)).mpr rfl)

theorem Steps.scale (p : Steps G s A f) {u a : M.obj} (graph : M.Map u M.omega A)
    (run : M.Runs f u a) : Scale G s u := by
  have h (i) (hi : M.mem i M.omega) := (p.members _).mp (graph.2 i hi).1
  refine ⟨p.top,⟨graph.1,fun i hi => ⟨(h i hi).1,(graph.2 i hi).2⟩⟩,
    fun _ hi => (h _ hi).2.1,fun _ hi => (h _ hi).2.2,?_⟩
  intro i hi
  rw [M.run_eval p.graph graph run i hi]
  exact p.step _ (graph.2 _ hi).1

theorem bounded_codes (M : ZFCModel.{u}) (Y : M.obj) :
    ∃ Z, ∀ H : GroupCode M, M.sub H.carrier Y → M.mem H.code Z := by
  obtain ⟨D,d⟩ := M.cartesian Y Y
  obtain ⟨E,l⟩ := M.cartesian D Y
  obtain ⟨C,c⟩ := M.cartesian Y (M.power D)
  obtain ⟨B,b⟩ := M.cartesian (M.power E) C
  obtain ⟨Z,z⟩ := M.cartesian (M.power Y) B
  refine ⟨Z,?_⟩
  intro H sub
  have inv : M.mem H.inv (M.power D) := by
    apply (M.laws.power_spec _ _).mpr
    intro v hv
    obtain ⟨x,hx,rfl⟩ := H.unary.1 _ hv
    exact (d _).mpr ⟨_,_,sub _ hx,sub _ (H.unary.2 _ hx).1,rfl⟩
  have mul : M.mem H.mul (M.power E) := by
    obtain ⟨J,j,h⟩ := H.binary
    apply (M.laws.power_spec _ _).mpr
    intro v hv
    obtain ⟨p,hp,rfl⟩ := h.1 _ hv
    obtain ⟨x,y,hx,hy,eq⟩ := (j _).mp hp
    exact (l _).mpr ⟨_,_,(d _).mpr ⟨x,y,sub _ hx,sub _ hy,eq⟩,sub _ (h.2 _ hp).1,rfl⟩
  exact (z _).mpr ⟨_,_,(M.laws.power_spec _ _).mpr sub,(b _).mpr
    ⟨_,_,mul,(c _).mpr ⟨_,_,sub _ H.unit_mem,inv,rfl⟩,rfl⟩,rfl⟩

def RosterEntry (M : ZFCModel.{u}) (Y l d v A f ω o U c : M.obj) := ∃ a u X m e n q,
  M.mem a A ∧ M.sub a U ∧ M.Map u ω A ∧ M.atPair u o a ∧
  (∀ i x y j, M.atPair u i x → M.atPair f x y → j = M.succ i → M.atPair u j y) ∧
  Records M Y l d v u X m e n q ∧
  ∃ b r, b = M.ordered e n ∧ r = M.ordered m b ∧ c = M.ordered X r

theorem records_D (M : ZFCModel.{u}) (A a b c u X m e n q : Nat) :
    M.D (fun s => Records M (s A) (s a) (s b) (s c) (s u) (s X) (s m) (s e) (s n) (s q)) := by
  unfold Records
  apply D.both
  · apply D.some
    apply D.both
    · apply D.product
    · apply D.graph
  · unfold Kernel Close Half Mult
    sets16410

theorem entry_D (M : ZFCModel.{u}) (Y l d v A f ω o U c : Nat) :
    M.D (fun s => RosterEntry M (s Y) (s l) (s d) (s v) (s A) (s f) (s ω) (s o) (s U) (s c)) := by
  unfold RosterEntry
  repeat first | apply records_D | apply D.atom | apply D.atPair | apply D.orderedEq
               | apply D.graph | apply D.succEq | apply D.sub | apply D.both | apply D.imp
               | apply D.some | apply D.every

def Realizes (G : GroupCode M) (H : GroupCode M) (s U : M.obj) :=
  ∃ t q V, MetrizableSIN H t ∧ WeightLE H t M.K ∧ Hom G H q ∧
    ContinuousOn M G.carrier s t q ∧ M.mem V t ∧ M.mem H.id V ∧
      ∀ y, M.mem y G.carrier → M.mem (M.app q y) V → M.mem y U

theorem Steps.roster (p : Steps G s A f) (w : WeightLE G s M.K)
    {I : M.obj} (good : ∀ U, M.mem U I → M.mem U s ∧ M.mem G.id U) :
    ∃ L : HostList M, L.index = I ∧ ∀ U, M.mem U I → Realizes G (L.entry U) s U := by
  classical
  obtain ⟨Z,z⟩ := bounded_codes M (M.power G.carrier)
  obtain ⟨r,hr⟩ := M.relate I Z (push G.carrier (push G.mul (push G.id (push G.inv
    (push A (push f (push M.omega (M.env M.empty))))))))
    (fun a => RosterEntry M (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 0) (a 1))
    (by apply entry_D)
  let P := RosterEntry M G.carrier G.mul G.id G.inv A f M.omega M.empty
  change M.Rel I Z r P at hr
  have total (U) (hu : M.mem U I) : ∃ c, M.mem c Z ∧ P U c := by
    obtain ⟨a,v,e,sub,h⟩ := p.top.sin _ (good _ hu).1 (good _ hu).2
    have l := (p.members _).mpr ⟨v,e,(stable (G := G) (p.top.subsets _ v)).mpr h⟩
    obtain ⟨u,g,b⟩ := M.iterate p.graph l
    have sc := p.scale g b
    obtain ⟨X,m,e,n,q,sx,raw⟩ := sc.quotient
    exact ⟨_,z raw.group sx,a,u,X,m,e,n,q,l,sub,g,b.1,b.2,(records sc).mpr raw,_,_,rfl,rfl,rfl⟩
  obtain ⟨F,hF,k⟩ := ZFCModel.select hr total
  have each (U) (hu : M.mem U I) :
      ∃ H : GroupCode M, M.app F U = H.code ∧ Realizes G H s U := by
    obtain ⟨a,u,X,m,e,n,q,_,sub,g,l,b,d,i,j,rfl,rfl,eq⟩ := k U hu
    have sc := p.scale g (a := a) ⟨l,b⟩
    have raw := (records sc).mp d
    obtain ⟨t,top⟩ := uniform raw sc
    obtain ⟨V,v,h,c⟩ := top.refine
    refine ⟨raw.group,eq,t,q,V,top.metric,top.weight w,raw.hom,top.cont,v,h,?_⟩
    intro y hy e
    have a' := c y hy e
    rw [map_at g l] at a'
    exact sub _ a'
  let L (U : M.obj) := if h : M.mem U I then (each U h).choose else G
  have spec (U) (hu : M.mem U I) : M.app F U = (L U).code ∧ Realizes G (L U) s U := by
    simp only [L,dite_eq_left hu]
    exact (each U hu).choose_spec
  exact ⟨⟨I,L,F,Z,hF,fun U hu => (spec U hu).1⟩,rfl,fun U hu => (spec U hu).2⟩

/-- The actual §16.4.11 quotient family, with a single internal graph. -/
theorem factors (M : ZFCModel.{u}) : Factors M := by
  intro G s h w
  obtain ⟨A,f,p⟩ := steps h
  obtain ⟨B,size,sub,b⟩ := basic_section h.toGroupTopology w
  obtain ⟨I,k⟩ := M.cut B (M.env G.id) (fun z => M.mem (z 1) (z 0)) (by sets16410)
  change ∀ U, M.mem U I ↔ M.mem U B ∧ M.mem G.id U at k
  obtain ⟨L,e,l⟩ := p.roster w (I := I) fun U u =>
    ⟨sub _ ((k U).mp u).1,((k U).mp u).2⟩
  refine ⟨L,e.symm ▸ ZFCModel.trans (sub_bound (M := M) (a := I)
    (fun _ u => ((k _).mp u).1)) size,?_,?_⟩
  · intro i hi
    obtain ⟨t,_,_,v,z,_⟩ := l i (e ▸ hi)
    exact ⟨t,v,z⟩
  · intro U hu e'
    obtain ⟨V,v,r,j⟩ := b U hu G.id G.unit_mem e'
    have vi := (k V).mpr ⟨v,r⟩
    obtain ⟨t,q,W,z,d,m,c,y,o,i⟩ := l V vi
    exact ⟨V,e.symm ▸ vi,t,q,W,z,d,m,c,y,o,fun x hx h => j x (i _ hx h)⟩

end IU16411.Top
