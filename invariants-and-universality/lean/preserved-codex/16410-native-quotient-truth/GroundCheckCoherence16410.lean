import GroundCheckConstruction16410

/-! Coherence and global ground embedding in the same Cohen quotient.
The sole additional interface is existence of a transitive ground hull,
already independently checked as IU16410.NameProof.transitive_hull.
No ordinal, check-name, forcing, or embedding conclusion is assumed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU16410.CohenRealization
open IU11121.Forcing ZFCModel
variable {V : ZFCModel.{0}}

private def Paired (V : ZFCModel.{0}) (A B f h u v : V.obj) : Prop :=
  ∃ x, V.mem x A ∧ V.mem x B ∧ V.atPair f x u ∧ V.atPair h x v

private abbrev Along (C D : CheckChart V) (u v : V.obj) :=
  Paired V C.domain D.domain C.graph D.graph u v

private theorem along_flip {C D : CheckChart V} {u v : V.obj} (h : Along C D u v) :
    Along D C v u := by
  obtain ⟨x,hx,hx',hu,hv⟩ := h
  exact ⟨x,hx',hx,hv,hu⟩

private theorem along_entry {C D : CheckChart V} {u v p a : V.obj}
    (h : Along C D u v) (hp : V.AddCondition p) (entry : Entry (addOrder V) p a u) :
    ∃ b, Entry (addOrder V) p b v ∧ Along C D a b := by
  obtain ⟨x,hx,hx',fu,gv⟩ := h
  have uEq := map_at C.coded fu
  have vEq := map_at D.coded gv
  subst u v
  obtain ⟨q,_,e⟩ := entry
  obtain ⟨_,y,hy,ey⟩ := (C.entries x hx a q).mp e
  subst a
  let b := V.app D.graph y
  have top : IU11121.Forcing.Refines (addOrder V) p V.empty :=
    ⟨hp,empty_condition V,fun z h => (V.laws.empty_spec z h).elim⟩
  exact ⟨b,⟨V.empty,top,(D.entries x hx' b V.empty).mpr ⟨rfl,y,hy,rfl⟩⟩,
    ⟨y,C.transitive x hx y hy,D.transitive x hx' y hy,
      (C.coded.2 y (C.transitive x hx y hy)).2,(D.coded.2 y (D.transitive x hx' y hy)).2⟩⟩

/-- Two separately constructed internal check charts agree in the exact
quotient wherever their transitive domains meet. Their names are matched
at every condition by one ground-certified bisimulation. -/
theorem check_charts_match (C D : CheckChart V) {a p : V.obj}
    (ha : V.mem a C.domain) (ha' : V.mem a D.domain) (hp : V.AddCondition p) :
    Matches (addOrder V) p (V.app C.graph a) (V.app D.graph a) := by
  obtain ⟨P,hP⟩ := V.poset
  let W := V.sUnion (V.pair C.range D.range)
  let env := push C.domain (push D.domain (push C.graph (V.env D.graph)))
  have d : V.D (fun s => Paired V (s 5) (s 6) (s 7) (s 8) (s 0) (s 1) ∨
      Paired V (s 5) (s 6) (s 7) (s 8) (s 1) (s 0)) := by
    unfold Paired
    int16410
  obtain ⟨R,hR⟩ := V.relate W W env (fun s =>
    Paired V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1) ∨ Paired V (s 2) (s 3) (s 4) (s 5) (s 1) (s 0)) d
  have Wl {v : V.obj} (h : V.mem v C.range) : V.mem v W :=
    (V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),h⟩
  have Wr {v : V.obj} (h : V.mem v D.range) : V.mem v W :=
    (V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),h⟩
  have inW {a b : V.obj} (h : Along C D a b) : V.mem a W ∧ V.mem b W := by
    obtain ⟨x,hx,hy,ha,hb⟩ := h
    have e := map_at C.coded ha
    have f := map_at D.coded hb
    exact ⟨Wl (e ▸ (C.coded.2 _ hx).1),Wr (f ▸ (D.coded.2 _ hy).1)⟩
  have memR (a b : V.obj) : V.atPair R a b ↔ Along C D a b ∨ Along C D b a := by
    constructor
    · intro h
      obtain ⟨x,y,hx,hy,e⟩ := hR.1 _ h
      obtain ⟨rfl,rfl⟩ := ordered_inj e
      exact (hR.2 _ _ hx hy).mp h
    · rintro (h|h)
      · exact (hR.2 _ _ (inW h).1 (inW h).2).mpr (.inl h)
      · exact (hR.2 _ _ (inW h).2 (inW h).1).mpr (.inr h)
  obtain ⟨T,hT⟩ := V.cartesian P R
  have triple (q u v : V.obj) : Triples (addOrder V) T q u v ↔
      V.mem q P ∧ (Along C D u v ∨ Along C D v u) := by
    constructor
    · intro h
      obtain ⟨r,w,hr,hw,e⟩ := (hT _).mp h.2
      obtain ⟨rfl,rfl⟩ := ordered_inj e
      exact ⟨hr,(memR _ _).mp hw⟩
    · rintro ⟨hq,h⟩
      exact ⟨(hP _).mp hq,(hT _).mpr ⟨q,_,hq,(memR _ _).mpr h,rfl⟩⟩
  have forward {q u v : V.obj} (h : Triples (addOrder V) T q u v) :
      Forward (addOrder V) (Triples (addOrder V) T) q u v := by
    intro r b rl e
    rcases ((triple q u v).mp h).2 with left|right
    · obtain ⟨z,zv,mate⟩ := along_entry left rl.1 e
      exact ⟨r,z,self rl.1,zv,(triple _ _ _).mpr ⟨(hP _).mpr rl.1,.inl mate⟩⟩
    · obtain ⟨z,zv,mate⟩ := along_entry (along_flip right) rl.1 e
      exact ⟨r,z,self rl.1,zv,(triple _ _ _).mpr ⟨(hP _).mpr rl.1,.inr (along_flip mate)⟩⟩
  have cert : Certificate (addOrder V) T := by
    intro q u v tr
    have data := (triple q u v).mp tr
    exact ⟨forward tr,forward ((triple q v u).mpr ⟨data.1,data.2.symm⟩)⟩
  exact .coded (self hp) cert ((triple _ _ _).mpr ⟨(hP _).mpr hp,.inl
    ⟨a,ha,ha',(C.coded.2 a ha).2,(D.coded.2 a ha').2⟩⟩)

/-- Exact independent set-theoretic input, not a forcing premise. -/
def TransitiveCover (V : ZFCModel.{0}) : Prop :=
  ∀ x, ∃ A, V.isTrans A ∧ V.mem x A

private theorem chart_at (cover : TransitiveCover V) (x : V.obj) :
    ∃ C : CheckChart V, V.mem x C.domain := by
  obtain ⟨A,hA,hx⟩ := cover x
  obtain ⟨C,e⟩ := check_chart_exists V A hA
  exact ⟨C,e.symm ▸ hx⟩

/-- The actual raw ground name representation; different charts used in
this choice give the same quotient object by the checked coherence law. -/
noncomputable def groundQuotientMap (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) (x : V.obj) : g.Domain :=
  let C := (chart_at cover x).choose
  g.name (V.app C.graph x)

theorem groundQuotientMap_agrees (cover : TransitiveCover V) {F : GenericFilter V}
    (g : GenericOnAdd F) (C : CheckChart V) {a : V.obj} (ha : V.mem a C.domain) :
    groundQuotientMap cover g a = g.name (V.app C.graph a) := by
  obtain ⟨p,hp⟩ := F.nonempty
  exact g.name_eq.mpr ⟨p,hp,
    check_charts_match (chart_at cover a).choose C (chart_at cover a).choose_spec ha (F.condition _ hp)⟩

theorem groundQuotientMap_injective (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) : Function.Injective (groundQuotientMap cover g) := by
  intro a b e
  obtain ⟨C,h⟩ := chart_at cover (V.pair a b)
  have ha := C.transitive _ h a ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have hb := C.transitive _ h b ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  rw [groundQuotientMap_agrees cover g C ha,groundQuotientMap_agrees cover g C hb] at e
  obtain ⟨P,hP⟩ := V.poset
  have subeq : (⟨a,ha⟩ : {x // V.mem x C.domain}) = ⟨b,hb⟩ :=
    checkEmbed_injective hP C g (show checkEmbed C g ⟨a,ha⟩ = checkEmbed C g ⟨b,hb⟩ from e)
  exact congrArg Subtype.val subeq

theorem groundQuotientMap_members (cover : TransitiveCover V) {F : GenericFilter V}
    (g : GenericOnAdd F) (b : V.obj) (z : g.Domain) :
    g.mem z (groundQuotientMap cover g b) ↔
      ∃ a, V.mem a b ∧ groundQuotientMap cover g a = z := by
  obtain ⟨C,hb⟩ := chart_at cover b
  rw [groundQuotientMap_agrees cover g C hb]
  change g.mem z (checkEmbed C g ⟨b,hb⟩) ↔ _
  rw [checkEmbed_members]
  constructor
  · rintro ⟨⟨a,ha⟩,h,e⟩
    exact ⟨a,h,(groundQuotientMap_agrees cover g C ha).trans e⟩
  · rintro ⟨a,ha,e⟩
    have ha' := C.transitive b hb a ha
    exact ⟨⟨a,ha'⟩,ha,(groundQuotientMap_agrees cover g C ha').symm.trans e⟩

theorem groundQuotientMap_mem_iff (cover : TransitiveCover V) {F : GenericFilter V}
    (g : GenericOnAdd F) (a b : V.obj) :
    g.mem (groundQuotientMap cover g a) (groundQuotientMap cover g b) ↔ V.mem a b := by
  rw [groundQuotientMap_members cover g]
  exact ⟨fun ⟨q,h,e⟩ => groundQuotientMap_injective cover g e ▸ h,fun h => ⟨a,h,rfl⟩⟩

end IU16410.CohenRealization

#print axioms IU16410.CohenRealization.check_charts_match
#print axioms IU16410.CohenRealization.groundQuotientMap_agrees
#print axioms IU16410.CohenRealization.groundQuotientMap_injective
#print axioms IU16410.CohenRealization.groundQuotientMap_members
#print axioms IU16410.CohenRealization.groundQuotientMap_mem_iff
