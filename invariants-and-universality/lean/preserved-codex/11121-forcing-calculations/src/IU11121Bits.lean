import IU11121Boolean

/-! Extract the generic bit array from the actual fair product. Each
coordinate is decided by its internal singleton cylinder. No arbitrary
real-name representation or preservation argument is involved. -/
open IU16410 Set
namespace IU11121.Forcing
open Syntax
variable {M : Sets.{0}} {k j x b ν i y D : M.obj} {G : Set M.obj}

theorem singleton_iff (laws : M.ZFC) (a z : M.obj) : M.mem z (M.singleton a) ↔ z = a :=
  (laws.pair_spec _ _ _).trans (iff_of_eq (or_self _))

theorem successor_iff (laws : M.ZFC) (a z : M.obj) :
    M.mem z (M.succ a) ↔ M.mem z a ∨ z = a := by
  rw [IU16410.Sets.succ,laws.union_spec]
  constructor
  · rintro ⟨t,ht,hz⟩
    rcases (laws.pair_spec _ _ _).mp ht with rfl|rfl
    · exact Or.inl hz
    · exact Or.inr ((singleton_iff laws _ _).mp hz)
  · rintro (h|h)
    · exact ⟨_,(laws.pair_spec _ _ _).mpr (Or.inl rfl),h⟩
    · exact ⟨_,(laws.pair_spec _ _ _).mpr (Or.inr rfl),(singleton_iff laws _ _).mpr h⟩

theorem one_iff (laws : M.ZFC) (z : M.obj) : M.mem z M.one ↔ z = M.empty :=
  (successor_iff laws _ _).trans (or_iff_right (laws.empty_spec z))

theorem two_iff (laws : M.ZFC) (z : M.obj) : M.mem z M.two ↔ z = M.empty ∨ z = M.one :=
  (successor_iff laws _ _).trans (or_congr_left (one_iff laws z))

theorem one_ne (laws : M.ZFC) : M.one ≠ M.empty :=
  fun h => laws.empty_spec _ (h ▸ (one_iff laws M.empty).mpr rfl)

theorem singleton_map (laws : M.ZFC) (i : M.obj) {a y : M.obj} (hy : M.mem y a) :
    M.Map (M.singleton (M.ordered i y)) (M.singleton i) a ∧
    M.app (M.singleton (M.ordered i y)) i = y := by
  have t : M.atPair (M.singleton (M.ordered i y)) i y := (singleton_iff laws _ _).mpr rfl
  have e := laws.application _ _ _ t
    (fun z hz => second_field laws ((singleton_iff laws _ _).mp hz))
  refine ⟨⟨?_,?_⟩,e⟩
  · intro w hw
    exact ⟨i,(singleton_iff laws _ _).mpr rfl,by rw [e]; exact (singleton_iff laws _ _).mp hw⟩
  · intro u hu
    obtain rfl := (singleton_iff laws _ _).mp hu
    rw [e]
    exact ⟨hy,t⟩

theorem finite_singleton (laws : M.ZFC) (hi : M.mem i j) :
    FiniteSubset M (M.singleton i) j := by
  obtain ⟨m,e⟩ := singleton_map laws i ((one_iff laws M.empty).mpr rfl)
  refine ⟨fun z hz => ((singleton_iff laws _ _).mp hz).symm ▸ hi,
    M.one,laws.infinity.1.2 _ laws.infinity.1.1,_,m,?_,?_⟩
  · intro u v hu hv _
    exact ((singleton_iff laws _ _).mp hu).trans ((singleton_iff laws _ _).mp hv).symm
  · intro y hy
    exact ⟨i,(singleton_iff laws _ _).mpr rfl,e.trans ((one_iff laws _).mp hy).symm⟩

def BitEvent (M : Sets.{0}) (x i y D : M.obj) :=
  ∀ r, M.mem r D ↔ M.mem r x ∧ M.app r i = y

theorem bit_event (laws : M.ZFC) (fair : FairProduct M k j x b ν)
    (hi : M.mem i j) (hy : M.mem y M.two) : ∃ D, M.mem D b ∧ BitEvent M x i y D := by
  obtain ⟨e,h⟩ := laws.separation (entry 0 1 2) (push i (fun _ => y)) x
  have spec : BitEvent M x i y e := by
    intro r
    rw [h,holds_entry M _ laws]
    refine and_congr_right fun hr => ?_
    have m := (fair.2.1 r).mp hr
    change M.atPair r i y ↔ M.app r i = y
    exact ⟨fun h' => (map_unique laws m h').symm,fun a => a ▸ (m.2 i hi).2⟩
  obtain ⟨ma,ev⟩ := singleton_map laws i hy
  refine ⟨e,fair.2.2.1.2.1 _ ⟨_,_,finite_singleton laws hi,ma,?_⟩,spec⟩
  intro r
  rw [spec]
  apply and_congr_right
  intro _
  exact ⟨fun er u hu => by rw [(singleton_iff laws _ _).mp hu,er,ev],
    fun f => (f i ((singleton_iff laws _ _).mpr rfl)).trans ev⟩

theorem bit_decision (laws : M.ZFC) (fair : FairProduct M k j x b ν)
    (h : Generic (randomOrder laws fair.2.2.2.1) G) (hi : M.mem i j) :
    ∃ y, M.mem y M.two ∧ ∃ D ∈ G, BitEvent M x i y D := by
  have z := (two_iff laws M.empty).mpr (Or.inl rfl)
  have o := (two_iff laws M.one).mpr (Or.inr rfl)
  obtain ⟨d,md,ed⟩ := bit_event laws fair hi z
  obtain ⟨e,_,ee⟩ := bit_event laws fair hi o
  by_cases hd : d ∈ G
  · exact ⟨_,z,_,hd,ed⟩
  refine ⟨_,o,e,(filter_complement laws _ h md ?_).mpr hd,ee⟩
  intro r
  rw [ed,ee]
  refine ⟨fun u => ⟨u.1,fun v => one_ne laws (u.2.symm.trans v.2)⟩,?_⟩
  rintro ⟨m,n⟩
  exact ⟨m,((two_iff laws _).mp (((fair.2.1 r).mp m).2 i hi).1).resolve_left (fun t => n ⟨m,t⟩)⟩

theorem array (laws : M.ZFC) (fair : FairProduct M k j x b ν)
    (h : Generic (randomOrder laws fair.2.2.2.1) G) :
    ∃ bits : (i : M.obj) → M.mem i j → M.obj,
      (∀ i hi, M.mem (bits i hi) M.two ∧ ∃ D ∈ G, BitEvent M x i (bits i hi) D) ∧
      ∀ u a e, FiniteSubset M u j → M.Map a u M.two → Cylinder M x u a e → e ∈ G →
        ∀ i (hi : M.mem i j), M.mem i u → bits i hi = M.app a i := by
  classical
  choose bits spec using fun i (hi : M.mem i j) => bit_decision laws fair h hi
  refine ⟨bits,spec,?_⟩
  intro u a e _ _ ce he i hi ui
  obtain ⟨_,d,hd,ed⟩ := spec i hi
  have vd : Positive M b ν d := h.valid _ hd
  have ve : Positive M b ν e := h.valid _ he
  obtain ⟨v,hv⟩ := intersection laws d e
  have pos : Positive M b ν v := h.valid _
    ((filter_cap laws _ h vd.1 ve.1 hv).mpr ⟨hd,he⟩)
  by_contra ne
  apply pos.2
  have emp : v = M.empty := by
    apply laws.ext
    intro r
    refine ⟨fun m => ?_,fun m => (laws.empty_spec _ m).elim⟩
    have pair := (hv r).mp m
    exact (ne (((ed r).mp pair.1).2.symm.trans (((ce r).mp pair.2).2 i ui))).elim
  rw [emp]
  exact fair.2.2.2.1.2.2.2.1

#print axioms array
end IU11121.Forcing
