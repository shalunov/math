import IU611LocalCode

/-! The actual kernel on C and the two alternatives in the printed
application of Hjorth's theorem. These lemmas rule out an E₀ reduction
and convert a separating family to an injection. They do not assert a
dichotomy. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k s : M.obj}
variable {r l n u : M.obj}

def Kernel (M : Sets.{u}) (c p r : M.obj) :=
  Square M r c ∧ ∀ x y, M.mem x c → M.mem y c →
    (M.atPair r x y ↔ M.app p x = M.app p y)

def EquivalenceOn (M : Sets.{u}) (c r : M.obj) :=
  Square M r c ∧ (∀ x, M.mem x c → M.atPair r x x) ∧
  (∀ x y, M.mem x c → M.mem y c → M.atPair r x y → M.atPair r y x) ∧
  ∀ x y z, M.mem x c → M.mem y c → M.mem z c →
    M.atPair r x y → M.atPair r y z → M.atPair r x z

def Reduction (M : Sets.{u}) (c r : M.obj) := ∃ f, M.Map f c c ∧
  ∀ x y, M.mem x c → M.mem y c → (E0 M x y ↔ M.atPair r (M.app f x) (M.app f y))

def Separates (M : Sets.{u}) (c r d f : M.obj) :=
  M.Ordinal d ∧ M.Map f d (M.power c) ∧
  (∀ i, M.mem i d → M.app f i ≠ M.empty) ∧
  ∀ x y, M.mem x c → M.mem y c →
    (M.atPair r x y ↔ ∀ i, M.mem i d → (M.mem x (M.app f i) ↔ M.mem y (M.app f i)))

theorem kernelExists (hp : M.Map p c s) : ∃ r, Kernel M c p r := by
  let R := fun x y => ∃ i, M.atPair p x i ∧ M.atPair p y i
  have dr : DefRel M R := by apply D.binary;unfold R;fo
  obtain ⟨_,sq,e⟩ := binarySet c dr
  refine ⟨_,sq,fun x y hx hy => (e x y hx hy).trans ?_⟩
  constructor
  · rintro ⟨_,k,l⟩
    exact (val (graph hp) k).2.symm.trans (val (graph hp) l).2
  intro eq
  exact ⟨_,(hp.2 _ hx).2,by rw [eq];exact (hp.2 _ hy).2⟩

omit z in
theorem Kernel.equiv (h : Kernel M c p r) : EquivalenceOn M c r :=
  ⟨h.1,fun _ hx => (h.2 _ _ hx hx).mpr rfl,
    fun _ _ hx hy l => (h.2 _ _ hy hx).mpr ((h.2 _ _ hx hy).mp l).symm,
    fun _ _ _ hx hy hu l m => (h.2 _ _ hx hu).mpr
      (((h.2 _ _ hx hy).mp l).trans ((h.2 _ _ hy hu).mp m))⟩

theorem Kernel.noReduction (h : Kernel M c p r) (hc : Cantor M c) (hq : Quotient M c q)
    (hp : M.Map p c s) (ne : ¬ M.AtMost q s) : ¬ Reduction M c r := by
  rintro ⟨f,hf,k⟩
  obtain ⟨_,hg,e⟩ := compose hf hp
  apply ne
  apply (injectionIff hc hq).mpr
  refine ⟨_,hg,fun x y hx hy => ?_⟩
  rw [e _ hx,e _ hy,←h.2 _ _ (hf.2 _ hx).1 (hf.2 _ hy).1,←k _ _ hx hy]

theorem Kernel.pattern (h : Kernel M c p r) (hp : M.Map p c s) (o : M.Onto p c s)
    (sep : Separates M c r d f) :
    ∃ b, M.Map b s (M.power d) ∧ M.InjOn b s ∧
      ∀ x, M.mem x c → ∀ i, M.mem i d →
        (M.mem i (M.app b (M.app p x)) ↔ M.mem x (M.app f i)) := by
  let R := fun a v => ∃ x, M.atPair p x a ∧
    ∀ i, M.mem i v ↔ M.mem i d ∧ ∃ t, M.atPair f i t ∧ M.mem x t
  have dr : DefRel M R := by apply D.binary;unfold R;fo
  have ex (a) (ha : M.mem a s) : ∃ v, M.mem v (M.power d) ∧ R a v := by
    obtain ⟨x,hx,rfl⟩ := o _ ha
    obtain ⟨v,hv⟩ := separate d (P:=fun i => ∃ t, M.atPair f i t ∧ M.mem x t) (by fo)
    exact ⟨_,(z.power_spec ..).mpr (fun _ e => ((hv _).mp e).1),_,(hp.2 _ hx).2,hv⟩
  have out (x) (hx : M.mem x c) (v) (hv : R (M.app p x) v) (i) (hi : M.mem i d) :
      M.mem i v ↔ M.mem x (M.app f i) := by
    obtain ⟨y,hy,eq⟩ := hv
    obtain ⟨k,e⟩ := val (graph hp) hy
    have q := (sep.2.2.2 _ _ hx k).mp ((h.2 _ _ hx k).mpr e) _ hi
    rw [eq,and_iff_right hi,q]
    constructor
    · rintro ⟨t,m,l⟩
      rw [(val (graph sep.2.1) m).2] at l
      exact l
    exact fun l => ⟨_,(sep.2.1.2 _ hi).2,l⟩
  have un (a) (ha : M.mem a s) (u v) (hu : M.mem u (M.power d)) (hv : M.mem v (M.power d))
      (l : R a u) (m : R a v) : u = v := by
    obtain ⟨x,hx,rfl⟩ := o _ ha
    apply z.ext
    intro i
    by_cases hi : M.mem i d
    · exact (out _ hx _ l _ hi).trans (out _ hx _ m _ hi).symm
    exact iff_of_false (fun k => hi ((z.power_spec ..).mp hu _ k))
      (fun k => hi ((z.power_spec ..).mp hv _ k))
  obtain ⟨b,hb,k⟩ := makeGraph dr ex un
  have bit (x) (hx : M.mem x c) := out _ hx _ (k _ (hp.2 _ hx).1)
  refine ⟨_,hb,?_,bit⟩
  intro a u ha hu eq
  obtain ⟨x,hx,rfl⟩ := o _ ha
  obtain ⟨y,hy,rfl⟩ := o _ hu
  apply (h.2 _ _ hx hy).mp
  apply (sep.2.2.2 _ _ hx hy).mpr
  intro i hi
  rw [←bit _ hx _ hi,←bit _ hy _ hi,eq]

end IU611.L
