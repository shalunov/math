import IU13BModelSums

/-! The kernel consequence of the internal real-line test. -/
namespace IU13B.ModelBT.Line
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {L : Line M} {t b g k : M.obj}

theorem dirac_measurable (B : SigmaOn M L.X b) (hg : Measurable M L.X b g)
    (d : Dirac M L b g k) (E V : M.obj) (he : M.mem E b) :
    ∃ T, M.mem T b ∧ ∀ x, M.mem x T ↔ M.mem x L.X ∧ M.mem (M.productAt k x E) V := by
  obtain ⟨U,hu,p⟩ := hg.2 E he
  by_cases o : M.mem L.o V
  · by_cases z : M.mem L.z V
    · refine ⟨L.X,B.full,fun x => ⟨fun hx => ⟨hx,?_⟩,fun h => h.1⟩⟩
      by_cases m : M.mem (M.app g x) E
      · exact ((d _ _ hx he).1 m).symm ▸ o
      · exact ((d _ _ hx he).2 m).symm ▸ z
    · refine ⟨U,hu,fun x => (p x).trans (and_congr_right ?_)⟩
      intro hx
      constructor
      · exact fun m => ((d _ _ hx he).1 m).symm ▸ o
      · intro h
        exact Classical.byContradiction fun n => z ((d _ _ hx he).2 n ▸ h)
  · by_cases z : M.mem L.z V
    · obtain ⟨W,hw,w⟩ := B.compl _ hu
      refine ⟨W,hw,fun x => (w x).trans (and_congr_right ?_)⟩
      intro hx
      constructor
      · exact fun n => ((d _ _ hx he).2 fun m => n ((p _).mpr ⟨hx,m⟩)).symm ▸ z
      · exact fun h m => o ((d _ _ hx he).1 ((p _).mp m).2 ▸ h)
    · refine ⟨M.empty,B.empty,fun x => ⟨fun h => (M.laws.empty_spec _ h).elim,?_⟩⟩
      rintro ⟨hx,m⟩
      by_cases a : M.mem (M.app g x) E
      · exact (o ((d _ _ hx he).1 a ▸ m)).elim
      · exact (z ((d _ _ hx he).2 a ▸ m)).elim

theorem dirac_kernel (l : L.Valid) (B : SigmaOn M L.X b) (hg : Measurable M L.X b g) :
    ∃ k, L.Kernel b k ∧ Dirac M L b g k := by
  obtain ⟨k,h,d⟩ := dirac_table l hg.1 b
  refine ⟨k,⟨h,fun x hx => (d _ _ hx B.full).1 (hg.1.2 x hx).1,
    fun x hx => (d _ _ hx B.empty).2 (M.laws.empty_spec _),?_,
    fun _ _ _ hx he hd hu un => dirac_sum l d hx he hd hu un,
    fun _ _ he _ => dirac_measurable B hg d _ _ he⟩,d⟩
  intro x E hx he
  by_cases m : M.mem (M.app g x) E
  · rw [(d _ _ hx he).1 m]
    exact ⟨.inr l.pos,.inl rfl⟩
  · rw [(d _ _ hx he).2 m]
    exact ⟨.inl rfl,.inr l.pos⟩

theorem neighbors (l : L.Valid) {x : M.obj} (hx : M.mem x L.X) :
    (∃ a, M.mem a L.X ∧ L.lt a x) ∧ ∃ c, M.mem c L.X ∧ L.lt x c := by
  obtain ⟨P,hP,f,_⟩ := l.tables
  have closed (u v : M.obj) (hu : M.mem u L.X) (hv : M.mem v L.X) : M.mem (L.add u v) L.X :=
    (f.2 _ ((hP _).mpr ⟨u,v,hu,hv,rfl⟩)).1
  have left (u : M.obj) (hu : M.mem u L.X) : L.add L.z u = u :=
    (l.add_comm _ _ l.zero hu).trans (l.add_zero _ hu)
  obtain ⟨n,hn,eq⟩ := l.neg _ l.one
  have a := l.shift _ _ _ l.zero l.one hn l.pos
  rw [left n hn,eq] at a
  have lo := l.shift _ _ _ hn l.zero hx a
  have hi := l.shift _ _ _ l.zero l.one hx l.pos
  rw [left _ hx] at lo hi
  exact ⟨⟨_,closed _ _ hn hx,lo⟩,⟨_,closed _ _ l.one hx,hi⟩⟩

theorem singleton_event (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (B : Generated M L.X t b) {x : M.obj} (hx : M.mem x L.X) :
    ∃ S, M.mem S b ∧ ∀ y, M.mem y S ↔ y = x := by
  obtain ⟨U,h⟩ := M.cut L.X (M.env x) (fun s => ¬s 0 = s 1) (by int16410)
  change ∀ y, M.mem y U ↔ M.mem y L.X ∧ y ≠ x at h
  have op : L.Open U := by
    refine ⟨fun y hy => ((h _).mp hy).1,?_⟩
    intro y hy
    obtain ⟨m,n⟩ := (h _).mp hy
    obtain ⟨⟨a,ha,lo⟩,⟨c,hc,hi⟩⟩ := neighbors l m
    rcases l.total _ _ m hx with e|e|e
    · exact (n e).elim
    · refine ⟨a,x,ha,hx,lo,e,fun z hz _ ze => (h _).mpr ⟨hz,?_⟩⟩
      intro q
      exact l.irrefl x hx (q ▸ ze)
    · refine ⟨x,c,hx,hc,e,hi,fun z hz ze _ => (h _).mpr ⟨hz,?_⟩⟩
      intro q
      exact l.irrefl x hx (q ▸ ze)
  obtain ⟨S,m,w⟩ := B.sigma.compl U (B.opens _ ((top _).mpr op))
  refine ⟨S,m,fun y => (w _).trans ?_⟩
  rw [h]
  exact ⟨fun p => Classical.byContradiction (fun n => p.2 ⟨p.1,n⟩),
    fun e => ⟨e.symm ▸ hx,fun p => p.2 e⟩⟩

theorem kernel_of_realBT (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (B : Generated M L.X t b) (bt : L.RealBT t b) : L.KernelBT t b := by
  intro P hp A ha hs h
  apply bt P hp A ha hs
  intro f hf
  obtain ⟨k,hk,d⟩ := dirac_kernel l B.sigma (continuous_measurable B hf)
  obtain ⟨S,hS,s⟩ := singleton_event l top B l.one
  obtain ⟨T,hT,u⟩ := h k hk S hS
  refine ⟨T,hT,fun x => (u x).trans (and_congr_right ?_)⟩
  intro hx
  constructor
  · rintro ⟨E,he,a,m⟩
    have r := (s _).mp m
    by_cases n : M.mem (M.app f x) E
    · exact ((a _).mp n).2
    · have bad : L.z = L.o := ((d _ _ hx he).2 n).symm.trans r
      have q := l.pos
      rw [bad] at q
      exact (l.irrefl _ l.one q).elim
  · intro a
    obtain ⟨E,he,m⟩ := hs x hx
    exact ⟨E,he,m,(s _).mpr ((d _ _ hx he).1 ((m _).mpr ⟨(hf.1.2 _ hx).1,a⟩))⟩

theorem graph_of_coincidences (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (B : Generated M L.X t b) (bt : L.RealBT t b)
    {f P : M.obj} (hp : M.Product L.X L.X P) (hf : M.Map f L.X L.X)
    (co : ∀ g, Measurable M L.X b g → ∃ T, M.mem T b ∧
      ∀ x, M.mem x T ↔ M.mem x L.X ∧ M.app f x = M.app g x) :
    BorelSquare M P t f := by
  have pair (x y) (hx : M.mem x L.X) : M.atPair f x y ↔ M.app f x = y :=
    ⟨fun h => map_at hf h, fun e => e ▸ (hf.2 _ hx).2⟩
  refine bt P hp f ?_ ?_ ?_
  · intro z hz
    obtain ⟨x,hx,eq⟩ := hf.1 _ hz
    exact (hp _).mpr ⟨x,_,hx,(hf.2 _ hx).1,eq⟩
  · intro x hx
    obtain ⟨S,m,w⟩ := singleton_event l top B (hf.2 _ hx).1
    refine ⟨S,m,fun y => (w _).trans ?_⟩
    rw [pair _ _ hx]
    exact ⟨fun e => ⟨e.symm ▸ (hf.2 _ hx).1,e.symm⟩,fun a => a.2.symm⟩
  · intro g hg
    obtain ⟨T,m,w⟩ := co g (continuous_measurable B hg)
    exact ⟨T,m,fun x => (w x).trans (and_congr_right fun hx => (pair x _ hx).symm)⟩

end IU13B.ModelBT.Line
