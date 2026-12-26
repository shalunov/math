import IU841Homeo

open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

variable {X Y b m : M} {D A : M → Prop}

def transported (b m p : M) (A : M → Prop) :=
  ∀ a u v, A a → IU842.inverseImage b a u → (ap p a v ↔ ap m u v)

theorem mapLaw (h : d.ZF) (F : IU842.Field d.w X D) (n : IU842.named A)
    (hb : fn (el X) (el Y) b) (meas : ∀ a, A a → pulls b D a)
    (empty : A d.z) (lm : IU842.law d.z d.w D m) :
    ∃ p, IU842.law d.z d.w A p ∧ transported b m p A := by
  obtain ⟨B,hB⟩ := n
  let R (a v : M) := ∃ u, IU842.inverseImage b a u ∧ ap m u v
  have dr : Binary R := by
    intro α x y hx hy
    apply Form.ex
    exact Form.both (invDef b (Form.liftV hx) (Form.varAt _))
      (Form.apDef (Form.param _) (Form.varAt _) (Form.liftV hy))
  obtain ⟨p,hp,ep⟩ := collect h B (IU842.cut d.z d.w) R dr (by
    intro a ha
    obtain ⟨u,iu,du⟩ := meas _ ((hB _).mp ha)
    obtain ⟨v,uv,uniq⟩ := lm.1.2 u du
    refine ⟨v,⟨u,iu,uv⟩,?_⟩
    rintro w ⟨t,it,tw⟩
    obtain rfl := invUnique h it iu
    exact uniq w tw) (fun _ _ _ t => (lm.1.typed t.choose_spec.2).2)
  have fp := (fn842.mpr hp).dom (R := A) fun a => (hB a).symm
  have tr : transported b m p A := by
    intro a u v ha iu
    constructor
    · intro pv
      obtain ⟨t,it,tv⟩ := ((ep _ _).mp pv).2
      exact invUnique h it iu ▸ tv
    · exact fun uv => (ep _ _).mpr ⟨(hB _).mpr ha,u,iu,uv⟩
  refine ⟨p,⟨fp,?_,?_,?_⟩,tr⟩
  · refine (tr _ _ _ empty ?_).mpr lm.2.1
    exact fun _ => ⟨fun t => ((h.empty _).mp t).elim,
      fun ⟨_,_,t⟩ => ((h.empty _).mp t).elim⟩
  · intro a c e x y r ax cy er dis un
    obtain ⟨a',ia,mx⟩ := ((ep _ _).mp ax).2
    obtain ⟨c',ic,my⟩ := ((ep _ _).mp cy).2
    obtain ⟨e',ie,mr⟩ := ((ep _ _).mp er).2
    refine lm.2.2.1 _ _ _ _ _ _ mx my mr ?_ ?_
    · intro t ta tc
      obtain ⟨u,tu,ua⟩ := (ia t).mp ta
      exact dis u ua ((invMem hb ic tu).mp tc)
    · intro t
      constructor
      · intro te
        obtain ⟨u,tu,ue⟩ := (ie _).mp te
        exact ((un _).mp ue).imp (fun ua => (ia _).mpr ⟨_,tu,ua⟩)
          (fun uc => (ic _).mpr ⟨_,tu,uc⟩)
      · rintro (ta|tc)
        · obtain ⟨u,tu,ua⟩ := (ia _).mp ta
          exact (ie _).mpr ⟨_,tu,(un _).mpr (.inl ua)⟩
        · obtain ⟨u,tu,uc⟩ := (ic _).mp tc
          exact (ie _).mpr ⟨_,tu,(un _).mpr (.inr uc)⟩
  · intro f a r hf ua ar inc t
    obtain ⟨g,hg,eg⟩ := pullSeq h (fn842.mp hf) meas
    obtain ⟨u,_,uu⟩ := F.unions _ (fn842.mpr hg)
    have ia := pullUnion (fn842.mp hf) hg eg ua uu
    have ur := (tr a u r (fp.typed ar).1 ia).mp ar
    have gr : ∀ i j v w, E i j → ap g i v → ap g j w → sub v w := by
      intro i j v w ij iv jw x xv
      obtain ⟨c,ic,cv⟩ := (eg _ _).mp iv
      obtain ⟨e,je,ew⟩ := (eg _ _).mp jw
      obtain ⟨y,xy,yc⟩ := (cv x).mp xv
      exact (ew x).mpr ⟨y,xy,inc _ _ _ _ ij ic je y yc⟩
    rw [lm.2.2.2 _ _ _ (fn842.mpr hg) uu ur gr t]
    constructor
    · rintro ⟨i,v,s,iv,vs,ts⟩
      obtain ⟨c,ic,cv⟩ := (eg _ _).mp iv
      exact ⟨i,c,s,ic,(tr c v s (hf.typed ic).2 cv).mpr vs,ts⟩
    · rintro ⟨i,c,s,ic,cs,ts⟩
      obtain ⟨v,⟨_,iv⟩,_⟩ := hg.2 i (hf.typed ic).1
      obtain ⟨e,ie,ev⟩ := (eg _ _).mp iv
      obtain rfl := apUnique (fn842.mp hf) ie ic
      exact ⟨i,v,s,iv,(tr _ _ _ (hf.typed ie).2 ev).mp cs,ts⟩

theorem invWhole (hb : fn (el X) (el Y) b) : IU842.inverseImage b Y X :=
  fun x => ⟨fun hx => by
    obtain ⟨y,⟨hy,xy⟩,_⟩ := hb.2 x hx
    exact ⟨y,xy,hy⟩,fun ⟨_,xy,_⟩ => (apTyped hb.1 xy).1⟩

theorem invOther {f g : M} (hf : fn (el X) (el Y) f) (hg : fn (el Y) (el X) g)
    (rev : ∀ x y, ap f x y ↔ ap g y x) {a u : M}
    (ha : sub a Y) (iv : IU842.inverseImage f a u) : IU842.inverseImage g u a := by
  intro y
  constructor
  · intro ya
    obtain ⟨x,⟨_,yx⟩,_⟩ := hg.2 y (ha y ya)
    exact ⟨x,yx,(iv _).mpr ⟨_,(rev _ _).mpr yx,ya⟩⟩
  · rintro ⟨x,yx,xu⟩
    exact (invMem hf iv ((rev _ _).mpr yx)).mp xu

variable {P f g : M}

theorem lawF (h : d.Inputs K) (c : Chart d P f g) (lm : IU842.law d.z d.w d.bor m) :
    ∃ p, IU842.law d.z d.w (IU842.bor d.w P) p ∧ transported f m p (IU842.bor d.w P) := by
  obtain ⟨B,hB,_⟩ := (zf842 h.zf).borelSet P
  exact mapLaw h.zf (nativeBor h).2 ⟨B,hB⟩ c.toSubset (borF h c)
    ((zf842 h.zf).compactBorel ((zf842 h.zf).emptyCompact P)) lm

theorem lawG (h : d.Inputs K) (c : Chart d P f g)
    (lm : IU842.law d.z d.w (IU842.bor d.w P) m) :
    ∃ p, IU842.law d.z d.w d.bor p ∧ transported g m p d.bor :=
  mapLaw h.zf ((zf842 h.zf).borelField P) (nativeBor h).1 c.toGraph (borG h c)
    ((bor822 h _).mp (IU822Internal.zf_borel_empty (zf822 h.zf) (zero822 h.zf))) lm

end IU841.Link
