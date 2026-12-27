import IU11121FiniteProduct
/-! Actual finite pattern tables. An event is represented by exactly
the assignments that occur on its finite controlling domain. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
open IU11121.Extension (Controls)

def Table (V : ZFCModel.{0}) (u e A : V.obj) :=
  ∀ a, V.mem a A ↔ V.Map a u V.two ∧ ∃ r, V.mem r e ∧ V.sub a r

def Reads (V : ZFCModel.{0}) (x A e : V.obj) :=
  ∀ r, V.mem r e ↔ V.mem r x ∧ ∃ a, V.mem a A ∧ V.sub a r

theorem graph_sub (m : V.Map a u V.two) (l : V.Map r j V.two) (sub : V.sub u j) :
    V.sub a r ↔ ∀ i, V.mem i u → V.app r i = V.app a i := by
  constructor
  · exact fun s i hi => map_at l (s _ (m.2 _ hi).2)
  · intro h z hz
    obtain ⟨i,hi,rfl⟩ := m.1 _ hz
    exact h i hi ▸ (l.2 _ (sub _ hi)).2

theorem tabulate (V : ZFCModel.{0}) (u e : V.obj) : ∃ A, Table V u e A := by
  obtain ⟨D,hD⟩ := V.map_space u V.two
  obtain ⟨A,h⟩ := V.cut D (V.env e)
    (fun z => ∃ r, V.mem r (z 1) ∧ V.sub (z 0) r) (by sets16410)
  exact ⟨A,fun a => (h a).trans (and_congr (hD a) Iff.rfl)⟩

theorem evaluates (sp : Space V j x) (ax : V.sub e x) (uj : V.sub u j)
    (dep : Controls V x e u) (ta : Table V u e a) (mr : V.mem r x)
    (w : V.Map t u V.two) (sub : V.sub t r) : V.mem t a ↔ V.mem r e := by
  have m := (sp _).mp mr
  constructor
  · intro h
    obtain ⟨_,s,se,ts⟩ := (ta _).mp h
    have sx := ax _ se
    have l := (sp _).mp sx
    refine (dep _ _ sx mr ?_).mp se
    intro i z hi
    have eq := ((graph_sub (V := V) w l uj).mp ts i hi).trans
      ((graph_sub (V := V) w m uj).mp sub i hi).symm
    exact ⟨fun p => (eq.symm.trans (map_at l p)) ▸ (m.2 _ (uj _ hi)).2,
      fun p => (eq.trans (map_at m p)) ▸ (l.2 _ (uj _ hi)).2⟩
  · exact fun h => (ta _).mpr ⟨w,r,h,sub⟩

theorem table_reads (sp : Space V j x) (ax : V.sub e x) (uj : V.sub u j)
    (dep : Controls V x e u) (ta : Table V u e a) : Reads V x a e := by
  intro r
  constructor
  · intro h
    have mr := (sp _).mp (ax _ h)
    obtain ⟨t,w,p⟩ := restrict_map (V := V) mr uj
    have s := (graph_sub (V := V) w mr uj).mpr fun i hi => (p i hi).symm
    exact ⟨ax _ h,t,(ta _).mpr ⟨w,_,h,s⟩,s⟩
  · rintro ⟨m,t,h,s⟩
    exact (evaluates sp ax uj dep ta m ((ta _).mp h).1 s).mp h

theorem table_small (fin : FiniteSet V u) (ta : Table V u e a) : FiniteSet V a := by
  obtain ⟨x,hx⟩ := V.map_space u V.two
  exact fin_sub (finite_space fin hx) fun z hz => (hx _).mpr ((ta _).mp hz).1

theorem raw_controls (sp : Space V j x) (sub : V.sub u j) (z : Cylinder V.toSets x u a e) :
    Controls V x e u := by
  intro r t rx tx eq
  have same (i) (h : V.mem i u) : V.app r i = V.app t i :=
    map_at ((sp _).mp rx) ((eq i _ h).mpr (((sp _).mp tx).2 _ (sub i h)).2)
  rw [z,z]
  exact ⟨fun h => ⟨tx,fun i m => (same _ m).symm.trans (h.2 i m)⟩,
    fun h => ⟨rx,fun i m => (same _ m).trans (h.2 i m)⟩⟩

theorem single_table (sp : Space V j x) (sub : V.sub u j)
    (ma : V.Map a u V.two) (z : Cylinder V.toSets x u a e) :
    Table V u e (V.singleton a) := by
  intro t
  rw [Forcing.singleton_iff V.laws]
  constructor
  · rintro rfl
    obtain ⟨r,m,p⟩ := pad (V := V) sub ma
    have h (i) (hi : V.mem i u) := (p i (sub i hi)).1 hi
    exact ⟨ma,r,(z r).mpr ⟨(sp _).mpr m,h⟩,(graph_sub (V := V) ma m sub).mpr h⟩
  · rintro ⟨mt,r,re,tr⟩
    obtain ⟨rx,h⟩ := (z r).mp re
    exact V.map_ext mt ma (fun i hi => ((graph_sub (V := V) mt ((sp _).mp rx) sub).mp tr i hi).symm.trans
      (h i hi))

theorem event_cup (alg : Algebra V j x b) (m : V.mem a b) (l : V.mem d b) :
    ∃ e, V.mem e b ∧ UnionOf V.toSets a d e := by
  obtain ⟨q,hq⟩ := difference V.laws x a
  obtain ⟨t,ht⟩ := difference V.laws q d
  obtain ⟨w,hw⟩ := difference V.laws x t
  have s := alg.2.1
  have diff := s.2.2.1
  refine ⟨w,diff _ _ _ s.2.1 (diff _ _ _ (diff _ _ _ s.2.1 m hq) l ht) hw,?_⟩
  intro z
  rw [hw,ht,hq]
  constructor
  · rintro ⟨zx,h⟩
    exact or_iff_not_imp_left.mpr fun n => Classical.byContradiction fun v => h ⟨⟨zx,n⟩,v⟩
  · rintro (za|zd)
    · exact ⟨(V.laws.power_spec _ _).mp (s.1 _ m) z za,fun t => t.1.2 za⟩
    exact ⟨(V.laws.power_spec _ _).mp (s.1 _ l) z zd,fun t => t.2 zd⟩

theorem table_event (alg : Algebra V j x b) (fin : FiniteSubset V.toSets u j)
    (sp : Space V u y) (ay : V.sub a y) : ∃ e, V.mem e b ∧ Reads V x a e := by
  obtain ⟨B,h⟩ := V.cut (V.power y) (push b (V.env x)) (fun s =>
    ∃ e, V.mem e (s 1) ∧ Reads V (s 2) (s 0) e) (by unfold Reads; sets16410)
  have read (w) : V.mem w B ↔ V.sub w y ∧ ∃ e, V.mem e b ∧ Reads V x w e :=
    (h _).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  suffices p : V.mem a B from ((read _).mp p).2
  refine finite_induction (V := V) (j := y) B ?_ ?_ ⟨ay,fin_sub (finite_space fin.2 sp) ay⟩
  · exact (read _).mpr ⟨(finite_zero V y).1,_,event_empty alg,fun r =>
      iff_of_false (V.laws.empty_spec _) (fun ⟨_,z,l,_⟩ => V.laws.empty_spec z l)⟩
  intro w i _ iy _ wb
  obtain ⟨wy,d,db,r⟩ := (read _).mp wb
  have mi := (sp _).mp iy
  obtain ⟨t,tb,ct,_⟩ := cylinder alg fin mi
  obtain ⟨e,eb,un⟩ := event_cup alg db tb
  refine (read _).mpr ⟨fun z hz => ((V.adjoin_iff _ _ _).mp hz).elim (wy z)
    (fun eq => eq.symm ▸ iy),e,eb,?_⟩
  intro z
  rw [un,r,ct]
  constructor
  · rintro (⟨zx,l,lw,lz⟩|⟨zx,q⟩)
    · exact ⟨zx,l,(V.adjoin_iff _ _ _).mpr (.inl lw),lz⟩
    exact ⟨zx,i,(V.adjoin_iff _ _ _).mpr (.inr rfl),
      (graph_sub (V := V) mi ((alg.1 _).mp zx) fin.1).mpr q⟩
  · rintro ⟨zx,l,m,s⟩
    rcases (V.adjoin_iff _ _ _).mp m with lw|rfl
    · exact .inl ⟨zx,l,lw,s⟩
    exact .inr ⟨zx,(graph_sub (V := V) mi ((alg.1 _).mp zx) fin.1).mp s⟩

theorem local_event (alg : Algebra V j x b) (h : Local V j x e) : V.mem e b := by
  obtain ⟨ax,u,fin,dep⟩ := h
  obtain ⟨y,sp⟩ := V.map_space u V.two
  obtain ⟨a,ta⟩ := tabulate V u e
  obtain ⟨w,hb,r⟩ := table_event (a := a) alg fin sp (fun z hz => (sp _).mpr ((ta _).mp hz).1)
  have re := table_reads alg.1 ax fin.1 dep ta
  exact (V.laws.ext e w fun z => (re _).trans (r _).symm).symm ▸ hb

end IU11121.ProductSpace
