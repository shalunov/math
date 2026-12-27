import OrdinalCopy1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

variable {H : GroupCode M} {f s : M.obj}

def Along (M : ZFCModel.{0}) (X t f V : M.obj) :=
  ∀ x, M.mem x X → ∀ a, M.atPair f x a → M.mem a V →
    ∃ U, M.mem U t ∧ M.mem x U ∧ ∀ y b, M.mem y U → M.atPair f y b → M.mem b V

def CopiedTopology (G H : GroupCode M) (t s f : M.obj) :=
  ∀ V, M.mem V s ↔ M.sub V H.carrier ∧ Along M G.carrier t f V

theorem copy_space (G H : GroupCode M) (t f : M.obj) :
    ∃ s, CopiedTopology G H t s f := by
  obtain ⟨s,c⟩ := M.cut (M.power H.carrier) (push G.carrier (push t (M.env f)))
    (fun v => Along M (v 1) (v 2) (v 3) (v 0)) (by unfold Along; sets16410)
  exact ⟨s,fun V => (c _).trans (and_congr_left' (M.laws.power_spec _ _))⟩

theorem open_image (a : GroupTopology G t) (j : Copy G H f) (c : CopiedTopology G H t s f)
    {U : M.obj} (hu : M.mem U t) : ∃ V, M.mem V s ∧
      (∀ x, M.mem x G.carrier → (M.mem (M.app f x) V ↔ M.mem x U)) ∧
      ∀ z, M.mem z V → ∃ x, M.mem x U ∧ M.app f x = z := by
  obtain ⟨V,h⟩ := M.cut H.carrier (push U (M.env f))
    (fun v => ∃ x, M.mem x (v 1) ∧ M.atPair (v 2) x (v 0)) (by sets16410)
  have out (z) (hz : M.mem z V) : ∃ x, M.mem x U ∧ M.app f x = z := by
    obtain ⟨_,x,hx,e⟩ := (h _).mp hz
    exact ⟨x,hx,map_at j.map e⟩
  have read (x) (hx : M.mem x G.carrier) : M.mem (M.app f x) V ↔ M.mem x U := by
    constructor
    · intro hit
      obtain ⟨y,hy,e⟩ := out _ hit
      exact j.inj _ _ (a.subsets _ hu _ hy) hx e ▸ hy
    · exact fun xu => (h _).mpr ⟨(j.map.2 _ hx).1,x,xu,(j.map.2 _ hx).2⟩
  refine ⟨V,(c _).mpr ⟨fun z hz => ((h _).mp hz).1,?_⟩,read,out⟩
  intro x hx z xz zv
  rw [← map_at j.map xz] at zv
  refine ⟨U,hu,(read x hx).mp zv,fun y b yu yb => ?_⟩
  exact map_at j.map yb ▸ (read _ (a.subsets _ hu _ yu)).mpr yu

theorem copy_topology (a : GroupTopology G t) (j : Copy G H f)
    (c : CopiedTopology G H t s f) : GroupTopology H s ∧ TopEmbedding G H t s f := by
  have pull (V) (hv : M.mem V s) (x) (hx : M.mem x G.carrier) (hit : M.mem (M.app f x) V) :
      ∃ U, M.mem U t ∧ M.mem x U ∧ ∀ y, M.mem y U → M.mem (M.app f y) V := by
    obtain ⟨U,hu,xu,loc⟩ := ((c _).mp hv).2 x hx _ (j.map.2 _ hx).2 hit
    exact ⟨U,hu,xu,fun y hy => loc y _ hy (j.map.2 _ (a.subsets _ hu _ hy)).2⟩
  refine ⟨⟨fun _ h => ((c _).mp h).1,(c _).mpr ⟨?_,?_⟩,(c _).mpr ⟨fun _ h => h,?_⟩,
    ?_,?_,?_,?_⟩,⟨⟨j.map,j.unit,j.prod⟩,j.inj⟩,pull,?_⟩
  · exact fun x hx => (M.laws.empty_spec _ hx).elim
  · exact fun _ _ _ _ hx => (M.laws.empty_spec _ hx).elim
  · exact fun _ hx _ _ _ => ⟨_,a.univ,hx,fun _ _ _ e => (pair_domain j.map e).2⟩
  · intro F sub
    refine (c _).mpr ⟨?_,?_⟩
    · intro z hz
      obtain ⟨V,vf,zv⟩ := (M.laws.union_spec _ _).mp hz
      exact ((c _).mp (sub V vf)).1 _ zv
    · intro x hx z xz hz
      obtain ⟨V,vf,zv⟩ := (M.laws.union_spec _ _).mp hz
      obtain ⟨U,hu,xu,loc⟩ := ((c _).mp (sub V vf)).2 _ hx _ xz zv
      exact ⟨U,hu,xu,fun y b yu e => (M.laws.union_spec _ _).mpr ⟨V,vf,loc _ _ yu e⟩⟩
  · intro A B C ha hb meetC
    refine (c _).mpr ⟨fun _ h => ((c _).mp ha).1 _ ((meetC _).mp h).1,?_⟩
    intro x hx z xz hz
    obtain ⟨za,zb⟩ := (meetC _).mp hz
    obtain ⟨U,hu,xu,p⟩ := ((c _).mp ha).2 _ hx _ xz za
    obtain ⟨V,hv,xv,q⟩ := ((c _).mp hb).2 _ hx _ xz zb
    obtain ⟨W,hw,xw,wu,wv⟩ := common G a hu hv xu xv
    exact ⟨W,hw,xw,fun y b yw e => (meetC _).mpr ⟨p _ _ (wu _ yw) e,q _ _ (wv _ yw) e⟩⟩
  · intro b z hb hz V hv hit
    obtain ⟨x,hx,rfl⟩ := j.onto _ hb
    obtain ⟨y,hy,rfl⟩ := j.onto _ hz
    rw [← j.prod _ _ hx hy] at hit
    obtain ⟨U,hu,u,loc⟩ := pull _ hv _ (product_mem G hx hy) hit
    obtain ⟨A,B,ha,hb,xa,yb,m⟩ := a.mul _ _ hx hy _ hu u
    obtain ⟨L,hl,l,outL⟩ := open_image G a j c ha
    obtain ⟨R,hr,r,outR⟩ := open_image G a j c hb
    refine ⟨L,R,hl,hr,(l _ hx).mpr xa,(r _ hy).mpr yb,?_⟩
    intro u v ul vr
    obtain ⟨w,wa,rfl⟩ := outL _ ul
    obtain ⟨z,zb,rfl⟩ := outR _ vr
    rw [← j.prod _ _ (a.subsets _ ha _ wa) (a.subsets _ hb _ zb)]
    exact loc _ (m _ _ wa zb)
  · intro b hb V hv hit
    obtain ⟨x,hx,rfl⟩ := j.onto _ hb
    rw [← j.inv _ hx] at hit
    obtain ⟨U,hu,u,loc⟩ := pull _ hv _ (inverse_mem G hx) hit
    obtain ⟨A,ha,xa,m⟩ := a.inv _ hx _ hu u
    obtain ⟨L,hl,l,outL⟩ := open_image G a j c ha
    refine ⟨L,hl,(l _ hx).mpr xa,?_⟩
    intro z zl
    obtain ⟨w,wa,rfl⟩ := outL _ zl
    rw [← j.inv _ (a.subsets _ ha _ wa)]
    exact loc _ (m _ wa)
  · intro U hu x hx xu
    obtain ⟨V,hv,e,_⟩ := open_image G a j c hu
    exact ⟨V,hv,(e _ hx).mpr xu,fun _ hy => (e _ hy).mp⟩

end IU1796.Ground
