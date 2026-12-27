import IU13BModelPreimage

/-! Internal partial sums of the Dirac kernel on disjoint sequences.
The domain of the partial sums is the model's omega, including all its
nonstandard members when present. -/
namespace IU13B.ModelBT.Line
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {L : Line M} {X D b k g e x : M.obj}

theorem indicator (l : L.Valid) (D X : M.obj) :
    ∃ p, M.Map p X L.X ∧ ∀ i, M.mem i X →
      (M.mem i D → M.app p i = L.o) ∧ (¬M.mem i D → M.app p i = L.z) := by
  obtain ⟨p,h⟩ := M.relate X L.X (push D (push L.o (M.env L.z)))
    (fun s => (M.mem (s 0) (s 2) → s 1 = s 3) ∧ (¬M.mem (s 0) (s 2) → s 1 = s 4))
    (by int16410)
  refine ⟨p,h.map ?_⟩
  intro i _
  by_cases m : M.mem i D
  · exact ⟨L.o,l.one,⟨fun _ => rfl, fun n => (n m).elim⟩,fun _ _ a => a.1 m⟩
  · exact ⟨L.z,l.zero,⟨fun n => (m n).elim,fun _ => rfl⟩,fun _ _ a => a.2 m⟩

def Dirac (M : ZFCModel.{u}) (L : Line M) (b g k : M.obj) : Prop :=
  ∀ x E, M.mem x L.X → M.mem E b →
    (M.mem (M.app g x) E → M.productAt k x E = L.o) ∧
    (¬M.mem (M.app g x) E → M.productAt k x E = L.z)

theorem dirac_table (l : L.Valid) (hg : M.Map g L.X L.X) (b : M.obj) :
    ∃ k, (∃ D, M.Product L.X b D ∧ M.Map k D L.X) ∧ Dirac M L b g k := by
  obtain ⟨D,hD⟩ := M.cartesian L.X b
  obtain ⟨T,hT⟩ := M.cut D (M.env g)
    (fun s => ∃ x E y, s 0 = M.ordered x E ∧ M.atPair (s 1) x y ∧ M.mem y E)
    (by int16410)
  obtain ⟨k,hk,H⟩ := indicator l T D
  refine ⟨k,⟨D,hD,hk⟩,fun x E hx hE => ?_⟩
  have m := (hD _).mpr ⟨x,E,hx,hE,rfl⟩
  refine ⟨fun a => (H _ m).1 ((hT _).mpr ⟨m,x,E,_,rfl,(hg.2 _ hx).2,a⟩),
    fun a => (H _ m).2 (fun n => ?_)⟩
  obtain ⟨_,u,V,y,q,f,r⟩ := (hT _).mp n
  obtain ⟨eq,ev⟩ := ordered_inj (M := M) (show M.ordered x E = M.ordered u V from q)
  subst u V
  exact a ((map_at hg f).symm ▸ r)

theorem initial_hit (l : L.Valid) (he : M.Map e M.omega b) (y : M.obj) :
    ∃ p, M.Map p M.omega L.X ∧ ∀ i, M.mem i M.omega →
      ((∃ j, M.mem j i ∧ M.mem y (M.app e j)) → M.app p i = L.o) ∧
      (¬(∃ j, M.mem j i ∧ M.mem y (M.app e j)) → M.app p i = L.z) := by
  obtain ⟨D,hD⟩ := M.cut M.omega (push e (M.env y))
    (fun s => ∃ j E, M.mem j (s 0) ∧ M.atPair (s 1) j E ∧ M.mem (s 2) E)
    (by int16410)
  obtain ⟨p,hp,w⟩ := indicator l D M.omega
  refine ⟨p,hp,fun i hi => ⟨?_,?_⟩⟩
  · rintro ⟨j,hj,m⟩
    exact (w _ hi).1 ((hD _).mpr ⟨hi,j,_,hj,(he.2 _ (M.omega_ord.1 _ hi _ hj)).2,m⟩)
  · intro n
    apply (w _ hi).2
    intro h
    obtain ⟨_,j,E,hj,f,m⟩ := (hD _).mp h
    exact n ⟨j,hj,(map_at he f).symm ▸ m⟩

theorem dirac_sum (l : L.Valid) (d : Dirac M L b g k)
    (hx : M.mem x L.X) (he : M.Map e M.omega b) (hd : Disjoint (M := M) e)
    {U : M.obj} (hu : M.mem U b) (un : UnionOf M e U) :
    L.Sum k x e (M.productAt k x U) := by
  let y := M.app g x
  obtain ⟨p,hp,H⟩ := initial_hit l he y
  have start := (H _ M.laws.infinity.1.1).2
    (fun ⟨j,hj,_⟩ => M.laws.empty_spec _ hj)
  refine ⟨p,hp,start,?_,?_,?_⟩
  · intro i hi
    have hi' := M.laws.infinity.1.2 _ hi
    have di := d x _ hx (he.2 i hi).1
    by_cases m : M.mem y (M.app e i)
    · have n : ¬ ∃ j, M.mem j i ∧ M.mem y (M.app e j) := by
        rintro ⟨j,hj,a⟩
        have e' := hd _ _ (M.omega_ord.1 _ hi _ hj) hi _ a m
        exact not_self M i (e' ▸ hj)
      rw [(H _ hi').1 ⟨i,(M.mem_succ _ _).mpr (.inr rfl),m⟩,(H _ hi).2 n,di.1 m,
        l.add_comm _ _ l.zero l.one,l.add_zero _ l.one]
    · rw [di.2 m,l.add_zero _ (hp.2 _ hi).1]
      by_cases p0 : ∃ j, M.mem j i ∧ M.mem y (M.app e j)
      · obtain ⟨j,hj,a⟩ := p0
        rw [(H _ hi').1 ⟨j,(M.mem_succ _ _).mpr (.inl hj),a⟩,(H _ hi).1 ⟨j,hj,a⟩]
      · rw [(H _ hi).2 p0]
        apply (H _ hi').2
        rintro ⟨j,hj,a⟩
        rcases (M.mem_succ _ _).mp hj with t|t
        · exact p0 ⟨j,t,a⟩
        · exact m (t ▸ a)
  · intro i hi
    by_cases m : ∃ j, M.mem j i ∧ M.mem y (M.app e j)
    · rw [(H _ hi).1 m]
      obtain ⟨j,hj,a⟩ := m
      exact .inl ((d x _ hx hu).1 ((un y).mpr ⟨j,M.omega_ord.1 _ hi _ hj,a⟩)).symm
    · rw [(H _ hi).2 m]
      by_cases n : M.mem y U
      · rw [(d x _ hx hu).1 n]
        exact .inr l.pos
      · exact .inl ((d x _ hx hu).2 n).symm
  · intro u _ upper
    by_cases m : M.mem y U
    · obtain ⟨i,hi,a⟩ := (un _).mp m
      have t := M.laws.infinity.1.2 _ hi
      rw [(d x _ hx hu).1 m,← (H _ t).1 ⟨i,(M.mem_succ _ _).mpr (.inr rfl),a⟩]
      exact upper _ t
    · rw [(d x _ hx hu).2 m,← start]
      exact upper _ M.laws.infinity.1.1

end IU13B.ModelBT.Line
