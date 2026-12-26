import IU841Events

/-! The common exceptional set argument. All measures, events, maps and tests
are elements of a single structure. Predicates in AE and Null carry actual
internal covers. These definitions do not assume their operands are internal. -/
open FirstOrder
namespace IU841
universe u
variable {M : Type u} [Language.graph.Structure M]
namespace Data

variable (d : Data M)
def AE (L : M) (P : M → Prop) :=
  ∃ Z, d.bor Z ∧ ap L Z d.O ∧ ∀ x, E x d.C → ¬ E x Z → P x
def Null (K : M) (P : M → Prop) :=
  ∃ a, ap K a d.O ∧ ∀ y, P y → E y a
def diff (P Q : M → Prop) := fun y => P y ∧ ¬ Q y
def apart (P Q : M → Prop) := fun y => ¬ (P y ↔ Q y)
def covers (T V : M) := ∀ x, E x d.C → ∀ y, d.hit V x y → d.hit T x y
def Optimal (L K T s : M) :=
  d.test L T ∧ d.score L K T s ∧
    ∀ V, d.test L V → ∃ v, d.score L K V v ∧ le v s
def AB (L K T D Z : M) :=
  d.test L T ∧ sub D d.Y ∧ d.bor Z ∧ ap L Z d.O ∧
    ∀ x, E x d.C → ¬ E x Z → d.same K T x D
def Avoids (L K D : M) :=
  ∀ V, d.test L V → d.AE L (fun x => d.Null K (diff (d.hit V x) (el D)))

variable {d} {L K T V R s t D Z η : M} {P Q : M → Prop}
theorem AE.mono (h : d.AE L P) (f : ∀ x, E x d.C → P x → Q x) : d.AE L Q := by
  obtain ⟨a,ha,h0,hu⟩ := h
  exact ⟨a,ha,h0,fun x hx hn => f x hx (hu x hx hn)⟩

theorem Null.mono (h : d.Null K P) (f : ∀ y, Q y → P y) : d.Null K Q := by
  obtain ⟨a,ha,hp⟩ := h
  exact ⟨a,ha,fun y hy => hp y (f y hy)⟩

theorem Null.transfer (h : d.Null K P) (hac : d.ac K η) : d.Null η P := by
  obtain ⟨a,ha,hp⟩ := h
  exact ⟨a,hac a ha,hp⟩

theorem AB.transfer (h : d.AB L K T D Z) (hac : d.ac K η) :
    d.AB L η T D Z := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  intro x hx hn
  obtain ⟨a,ha,h0⟩ := h.2.2.2.2 x hx hn
  exact ⟨a,ha,hac a h0⟩

theorem Avoids.transfer (h : d.Avoids L K D) (hac : d.ac K η) : d.Avoids L η D :=
  fun V hv => (h V hv).mono fun _ _ hh => hh.transfer hac

theorem Inputs.one_ne_zero (h : d.Inputs K) : d.I ≠ d.O := by
  intro he
  have hp := h.unitCode.2.1
  rw [he] at hp
  have hh := apUnique h.zero.1 hp (h.zeroDigits _ h.zf.inductiveNat.1)
  have hz : E d.z d.o := (h.zf.one d.z).mpr (.inr rfl)
  rw [hh] at hz
  exact (h.zf.empty _).mp hz

theorem Inputs.witness (h : d.Inputs K) (hl : d.fair L) (hp : d.AE L P) :
    ∃ x, E x d.C ∧ P x := by
  obtain ⟨Z,hZ,h0,hp⟩ := hp
  by_contra he
  have hc : d.C = Z := h.zf.ext _ _ fun x =>
    ⟨fun hx => Classical.byContradiction fun hn => he ⟨x,hx,hp x hx hn⟩, hZ.1 x⟩
  rw [← hc] at h0
  exact h.one_ne_zero (apUnique hl.1.1.1 hl.1.2 h0)

theorem Inputs.sameAE (h : d.Inputs K) (ha : d.AB L η T D Z) :
    d.AE L (fun x => d.Null η (apart (d.hit T x) (el D))) := by
  refine ⟨Z,ha.2.2.1,ha.2.2.2.1,?_⟩
  intro x hx hn
  obtain ⟨a,hs,h0⟩ := ha.2.2.2.2 x hx hn
  refine ⟨a,h0,fun y hy => (hs y).mpr ⟨?_,hy⟩⟩
  by_contra hn'
  exact hy ⟨fun ht => (hn' (h.hitType ht)).elim,
    fun hd => (hn' (ha.2.1 _ hd)).elim⟩

theorem Inputs.apartSet (h : d.Inputs K) (T x D : M) :
    ∃ a, sub a d.Y ∧ spec a (fun y => E y d.Y ∧ ¬ (d.hit T x y ↔ E y D)) := by
  have hd : (Set.univ : Set M).Definable₁ Language.graph
      {y | ¬ (d.hit T x y ↔ E y D)} :=
    Form.neg (Form.equiv (Form.hitDef d T (Form.param x) (Form.varAt (0 : Fin 1)))
      (Form.mem (Form.varAt _) (Form.param D)))
  obtain ⟨a,ha⟩ := h.zf.separation _ hd d.Y
  exact ⟨a,fun _ hi => ((ha _).mp hi).1,ha⟩

theorem num_le_refl {x : M} (h : d.num x) : le x x := by
  intro i a b ha hb
  rw [apUnique h.1 ha hb]
  exact subRefl _

theorem num_le_trans {x y z : M} (hy : d.num y) (hx : d.num x)
    (h : le x y) (k : le y z) : le x z := by
  intro i a b ha hb
  obtain ⟨c,hc,_⟩ := hy.1.2 i (apTyped hx.1.1 ha).1
  exact subTrans (h i a c ha hc.2) (k i c b hc.2 hb)

theorem integralNum {X p v : M} {F : M → M → Prop}
    (h : d.integral X p F v) : d.num v := by
  obtain ⟨_,_,_,hs⟩ := h
  exact hs.1

/-- A projected relation is the inverse image of an internal relation
under an internal tape map. -/
def lifted (p A B : M) :=
  ∀ x s, ap p x s → ∀ y, ap B x y ↔ ap A s y

def evenOdd (d : Data M) (p r : M) :=
  fn (el d.C) (el d.C) p ∧ fn (el d.C) (el d.C) r ∧
    ∀ x s t, ap p x s → ap r x t → ∀ i j k, d.na i i j → sc j k →
      ∀ a, (ap s i a ↔ ap x j a) ∧ (ap t i a ↔ ap x k a)

def isPull (d : Data M) (p T V : M) :=
  ∀ x s, ap p x s → ∀ y, d.hit V x y ↔ d.hit T s y

/-- The only uses of a null ideal in the common-test argument.
All quantifiers over null predicates refer to internal covers. -/
structure Ideals (d : Data M) (L K : M) : Prop where
  merge : ∀ {A B : M → Prop}, d.Null K A → d.Null K B →
    d.Null K (fun y => A y ∨ B y)
  down : ∀ a, sub a d.Y → d.Null K (el a) → ap K a d.O
  inter : ∀ {A B : M → Prop}, d.AE L A → d.AE L B →
    d.AE L (fun x => A x ∧ B x)

theorem Inputs.nullToSame (h : d.Inputs K) (i : d.Ideals L η)
    {x : M} (hn : d.Null η (apart (d.hit T x) (el D))) :
    d.same η T x D := by
  obtain ⟨a,ha,hs⟩ := h.apartSet T x D
  exact ⟨a,hs,i.down a ha (hn.mono fun _ hy => ((hs _).mp hy).2)⟩

theorem commonOfIndependent (h : d.Inputs K) (i : d.Ideals L K) (ht : d.test L T)
    (hi : ∃ r, E r d.C ∧
      d.AE L (fun x => d.Null K (apart (d.hit T x) (d.hit T r)))) :
    ∃ D Z, d.AB L K T D Z := by
  obtain ⟨r,_,Z,hZ,h0,he⟩ := hi
  obtain ⟨D,hD,hs⟩ := h.sectionSet T r
  refine ⟨D,Z,ht,hD,hZ,h0,?_⟩
  intro x hx hn
  apply h.nullToSame i
  apply (he x hx hn).mono
  intro y hy heq
  exact hy (heq.trans (hs y).symm)

theorem avoidsOfOptimal (h : d.Inputs K) (i : d.Ideals L K)
    (ha : d.AB L K T D Z)
    (hb : ∀ V, d.test L V →
      d.AE L (fun x => d.Null K (diff (d.hit V x) (d.hit T x)))) :
    d.Avoids L K D := by
  intro V hv
  refine (i.inter (hb V hv) (h.sameAE ha)).mono ?_
  intro x _ hh
  apply (i.merge hh.1 hh.2).mono
  intro y hy
  by_cases ht : d.hit T x y
  · exact .inr fun eq => hy.2 (eq.mp ht)
  · exact .inl ⟨hy.1,ht⟩

end Data
end IU841
