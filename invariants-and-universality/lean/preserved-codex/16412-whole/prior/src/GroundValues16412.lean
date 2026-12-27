import ConcreteSpectrum16412

/-! A single ground graph for both printed values, fixed before any generic.
On the actual quotient its agreement with the internal graph of attained
minima is equivalent to the preceding corollary's own omission clause. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3400000
namespace IU16410.Spectrum
open ZFCModel
universe u

variable {M : ZFCModel.{u}} {b r l : M.obj}

structure TwoValues (N : ZFCModel.{u}) (b r : N.obj) : Prop where
  graph : N.Map r (N.succ N.K) (N.succ b)
  branches : ∀ l, N.mem l (N.succ N.K) →
    (N.sub l N.omegaOne → N.app r l = N.one) ∧ (¬ N.sub l N.omegaOne → N.app r l = b)

theorem two_values (hb : M.Next M.K b) : ∃ r, TwoValues M b r := by
  have one : M.mem M.one b := hb.1.1.1 _ hb.2.1 _
    (M.laws.K_spec.1.1.1.1 _ (omega_lt_K M) _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1))
  obtain ⟨a,ha⟩ := M.relate (M.succ M.K) (M.succ b) (push M.omegaOne (push M.one (M.env b)))
    (fun s => (M.sub (s 0) (s 2) → s 1 = s 3) ∧ (¬ M.sub (s 0) (s 2) → s 1 = s 4))
    (by repeat' first | apply D.sub | apply D.neg | apply D.imp | apply D.both | apply D.equal)
  change M.Rel (M.succ M.K) (M.succ b) a (fun l q =>
    (M.sub l M.omegaOne → q = M.one) ∧ (¬ M.sub l M.omegaOne → q = b)) at ha
  obtain ⟨r,h,values⟩ := select ha (by
    intro x _
    by_cases s : M.sub x M.omegaOne
    · exact ⟨M.one,(M.mem_succ _ _).mpr (.inl one),fun _ => rfl,fun e => (e s).elim⟩
    · exact ⟨b,(M.mem_succ _ _).mpr (.inr rfl),fun e => (s e).elim,fun _ => rfl⟩)
  exact ⟨r,h,values⟩

theorem lift_two_values (E : CohenExtension.{u}) {q t : E.ground.obj}
    (h : TwoValues E.ground q t) :
    TwoValues E.extension (E.includeGround q) (E.includeGround t) := by
  let X := E.toGenericPair
  have pr := E.preserve E.ccc
  obtain ⟨map,read⟩ := E.toGenericPair.lift_map h.graph
  rw [E.toGenericPair.lift_succ,E.toGenericPair.lift_succ,pr.K] at map
  refine ⟨map,?_⟩
  intro l hl
  rw [← pr.K,← E.toGenericPair.lift_succ] at hl
  obtain ⟨x,hx,rfl⟩ := (E.membership _ _).mp hl
  have sub : E.extension.sub (E.includeGround x) E.extension.omegaOne ↔
      E.ground.sub x E.ground.omegaOne := by
    rw [← pr.omegaOne]
    constructor
    · exact fun s _ u => (X.lift_mem _ _).mp (s _ ((X.lift_mem _ _).mpr u))
    · intro s y hy
      obtain ⟨z,hz,rfl⟩ := (E.membership _ _).mp hy
      exact (X.lift_mem _ _).mpr (s z hz)
  rw [read _ hx,sub]
  constructor
  · intro small
    rw [(h.branches x hx).1 small]
    change E.includeGround (E.ground.succ E.ground.empty) = E.extension.succ E.extension.empty
    rw [E.toGenericPair.lift_succ,E.toGenericPair.lift_empty]
  · exact fun e => congrArg E.includeGround ((h.branches _ hx).2 e)

theorem TwoValues.read (h : TwoValues M b r) (hi : M.InfiniteCard l) (hk : M.sub l M.K) :
    (M.sub l M.omegaOne → M.app r l = M.one) ∧
    (M.sub M.omegaTwo l → M.app r l = b) := by
  have hl : M.mem l (M.succ M.K) := by
    apply (M.mem_succ _ _).mpr
    rcases compare_ord (M := M) hi.1.1 M.laws.K_spec.1.1.1 with eq|e|e
    · exact .inr eq
    · exact .inl e
    · exact (not_self M _ (hk _ e)).elim
  exact ⟨(h.branches _ hl).1,fun large => (h.branches _ hl).2 fun small =>
    not_self M _ (small _ (large _ M.laws.omegaTwo_spec.2.1))⟩

def Agrees (N : ZFCModel.{u}) (f r : N.obj) : Prop :=
  ∀ l, N.InfiniteCard l → N.sub l N.K → AllValues N f l (N.app r l)

theorem agrees_iff (E : CohenExtension.{u}) {q t D f : E.extension.obj}
    (hq : E.extension.Next E.extension.K q) (h : TwoValues E.extension q t)
    (hm : SpectrumMap E.extension q D f) :
    Agrees E.extension f t ↔ ExactSpectrum E.extension := by
  let N := E.extension
  constructor
  · intro all
    refine ⟨q,hq,?_⟩
    intro a ha hk
    have e := (hm.values ha hk).mp (all _ ha hk)
    have pair := h.read ha hk
    exact ⟨exhaustive (M := N) ha,fun s => (pair.1 s) ▸ e,
      fun g => ⟨powers_large E ha hk g hq,(pair.2 g) ▸ e⟩⟩
  · rintro ⟨b',hb,v⟩
    obtain rfl := next_unique (M := N) hq hb
    intro a ha hk
    apply (hm.values ha hk).mpr
    rcases v _ ha hk with ⟨s|s,small,large⟩
    · rw [(h.read ha hk).1 s]
      exact small s
    · rw [(h.read ha hk).2 s]
      exact (large s).2

/-- The graph r is fixed before F is quantified. The named graph f is the
simultaneous minimum, unconditionally, even before the last comparison. -/
theorem uniform_16412 (V : ZFCModel.{0}) (g : V.GCH) :
    ∃ k r, V.Next V.K k ∧ TwoValues V k r ∧ ∀ F : GenericFilter V,
      let E := onFilter g F
      let N := E.extension
      let b := E.includeGround k
      let t := E.includeGround r
      (∀ p, F.holds p ↔ N.mem (E.includeGround p) E.generic) ∧
        Computation E ∧ N.Next N.K b ∧ TwoValues N b t ∧
        ∃ D f, SpectrumMap N b D f ∧ NamedSchedule E b f ∧
          (Agrees N f t ↔ ExactSpectrum N) ∧ (Agrees N f t ↔ ContinuumOmission N) := by
  obtain ⟨k,hk,_⟩ := g _ V.laws.K_spec.1
  obtain ⟨r,hr⟩ := two_values (M := V) hk
  refine ⟨k,r,hk,hr,?_⟩
  intro F
  let E := onFilter g F
  have hb := next_lift E (k := k) hk
  have ht := lift_two_values E (q := k) (t := r) hr
  obtain ⟨D,f,h⟩ := spectrum_map E hb
  have e := agrees_iff E hb ht h
  exact ⟨filter_iff g F,compute E,hb,ht,D,f,h,name_schedule E hb h,e,
    e.trans (spectrum_iff_corollary E)⟩

end IU16410.Spectrum
