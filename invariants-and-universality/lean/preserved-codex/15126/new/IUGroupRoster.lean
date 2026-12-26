module
public import IUGroupStructural
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Group.ULift

/-!
# A finite product for the original variety in §15.12.6

Use all SI multiplication tables of bounded order satisfying the given
identities, modulo group isomorphism. Include one extra trivial factor.
The product and its bound depend only on the identities and the all-RF
hypothesis. In particular, no generating group is an input.
-/

@[expose] public section

open IU.Root.Ch17.JointGroups.Boundary
open scoped Cardinal

namespace IUGroupPrinted
noncomputable section
universe u v

namespace SIList

variable (E : Set (GroupWord × GroupWord)) (N : ℕ)

/-- Use the finite set without inheriting modular multiplication on `Fin n`. -/
def Label (n : ℕ) := Fin n

instance (n : ℕ) : Finite (Label n) := inferInstanceAs (Finite (Fin n))

/-- A group structure on a particular finite set is determined by its table. -/
theorem finite_structures (n : ℕ) : Finite (Group (Label n)) :=
  Finite.of_injective (fun g : Group (Label n) =>
    let := g
    (HMul.hMul : Label n → Label n → Label n)) (fun _ _ h => Group.ext h)

/-- All labelled SI models on the standard finite carriers of size at most `N`. -/
abbrev Table := Σ n : Fin (N + 1),
  {g : Group (Label n.val) // @GroupModels E _ g ∧ @GroupSI _ g}

theorem finite_tables : Finite (Table E N) := by
  let := finite_structures
  infer_instance

variable {E N}

def carrier (c : Table E N) : Type := Label c.1.val

instance (c : Table E N) : Group (carrier c) := c.2.val
instance (c : Table E N) : Finite (carrier c) := inferInstanceAs (Finite (Label c.1.val))

variable (E N)

/-- Forget the labels by identifying exactly isomorphic group tables. -/
def byIso : Setoid (Table E N) where
  r c d := Nonempty (carrier c ≃* carrier d)
  iseqv := {
    refl := fun c => ⟨MulEquiv.refl (carrier c)⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩ }

/-- The extra index `none` accounts for the trivial variety. -/
abbrev Index := Option (Quotient (byIso E N))

theorem finite_index : Finite (Index E N) := by
  let := finite_tables E N
  infer_instance

variable {E N}

/-- Each isomorphism class contributes one actual group. -/
def factor : Index E N → Type
  | none => Unit
  | some c => carrier c.out

instance factorGroup : ∀ i : Index E N, Group (factor i)
  | none => inferInstanceAs (Group Unit)
  | some c => inferInstanceAs (Group (carrier c.out))

instance factorFinite : ∀ i : Index E N, Finite (factor i)
  | none => inferInstanceAs (Finite Unit)
  | some c => inferInstanceAs (Finite (carrier c.out))

theorem factor_models (i : Index E N) : GroupModels E (factor i) := by
  cases i with
  | none => exact fun _ _ _ => Subsingleton.elim (α := Unit) _ _
  | some c => exact c.out.2.property.1

theorem factor_SI (c : Quotient (byIso E N)) : GroupSI (factor (some c)) :=
  c.out.2.property.2

theorem factor_iso_iff (c d : Quotient (byIso E N)) :
    Nonempty (factor (some c) ≃* factor (some d)) ↔ c = d :=
  Quotient.out_equiv_out (s := byIso E N)

/-- The monolith witness transports across any group isomorphism. -/
theorem si_of_equiv {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) (hs : GroupSI G) : GroupSI H := by
  obtain ⟨x, hx, hall⟩ := hs
  refine ⟨e x, fun h => hx (e.injective (h.trans (map_one e).symm)), ?_⟩
  intro K hK hne
  apply hall (K.comap e.toMonoidHom) (hK.comap _)
  intro he
  apply hne
  apply Subgroup.comap_injective (f := e.toMonoidHom) e.surjective
  rw [he, MonoidHom.comap_bot, MonoidHom.ker_eq_bot _ e.injective]

/-- Relabel a bounded SI model by a finite set, then pass to its representative. -/
theorem represented {G : Type u} [Group G] [Finite G]
    (hm : GroupModels E G) (hs : GroupSI G) (hb : #G ≤ N) :
    ∃ c : Quotient (byIso E N), Nonempty (G ≃* factor (some c)) := by
  let := Fintype.ofFinite G
  rw [Cardinal.mk_fintype] at hb
  let n : Fin (N + 1) := ⟨Fintype.card G, Nat.lt_succ_of_le (Nat.cast_le.mp hb)⟩
  let e : Label n.val ≃ G := (Fintype.equivFin G).symm
  let : Group (Label n.val) := e.group
  let f : Label n.val ≃* G := e.mulEquiv
  let d : Table E N :=
    ⟨n, e.group, hm.of_injective f.toMonoidHom f.injective, si_of_equiv f.symm hs⟩
  let c := Quotient.mk (byIso E N) d
  have hr : Nonempty (carrier c.out ≃* carrier d) :=
    Quotient.mk_out (s := byIso E N) d
  obtain ⟨r⟩ := hr
  exact ⟨c, ⟨f.symm.trans r.symm⟩⟩

end SIList

open SIList

variable (E : Set (GroupWord × GroupWord)) (h : AllRF.{u} E)

/-- The checked uniform SI bound for the original identities. -/
def bound : ℕ := (uniform_finite_SI_bound h).choose

/-- A lift of the full finite product, in the universe of the given models. -/
def roster : Type u := ULift.{u} (∀ i : Index E (bound E h), factor i)

instance : Group (roster E h) := by
  unfold roster
  infer_instance

instance : Finite (roster E h) := by
  let := finite_index E (bound E h)
  unfold roster
  infer_instance

def rosterEquiv : roster E h ≃* (∀ i : Index E (bound E h), factor i) :=
  { Equiv.ulift with map_mul' := fun _ _ => rfl }

theorem roster_models : GroupModels E (roster E h) :=
  (GroupModels.pi (fun i : Index E (bound E h) => factor_models i)).of_injective
    (rosterEquiv E h).toMonoidHom (rosterEquiv E h).injective

/-- A separating map to an SI factor obtained by two successive quotients. -/
theorem separates_factor {G : Type u} [Group G] (hm : GroupModels E G)
    {x y : G} (hne : x ≠ y) :
    ∃ (c : Quotient (byIso E (bound E h))) (f : G →* factor (some c)),
      Function.Surjective f ∧ f x ≠ f y := by
  let := h G hm
  obtain ⟨K, hK⟩ := Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite x y hne
  let q := QuotientGroup.mk' K.toSubgroup
  have hq := QuotientGroup.mk'_surjective K.toSubgroup
  have hqxy : (q x)⁻¹ * q y ≠ 1 := fun he => hK (eq_of_inv_mul_eq_one he)
  obtain ⟨L, hL, hxy, hs⟩ := exists_SI_quotient _ hqxy
  let p := QuotientGroup.mk' L
  have hp := QuotientGroup.mk'_surjective L
  have hm' := (hm.of_surjective q hq).of_surjective p hp
  have hb := (uniform_finite_SI_bound h).choose_spec _ hm' hs
  obtain ⟨c, ⟨e⟩⟩ := represented (N := bound E h) hm' hs hb
  refine ⟨c, e.toMonoidHom.comp (p.comp q), e.surjective.comp (hp.comp hq), ?_⟩
  intro he
  have hpq : p (q x) = p (q y) := e.injective he
  apply hxy
  apply (QuotientGroup.eq_one_iff _).mp
  change p ((q x)⁻¹ * q y) = 1
  rw [map_mul, map_inv, hpq, inv_mul_cancel]

/-- Extend the selected factor map by the common identity in every other factor. -/
theorem separates {G : Type u} [Group G] (hm : GroupModels E G)
    {x y : G} (hne : x ≠ y) : ∃ f : G →* roster E h, f x ≠ f y := by
  classical
  obtain ⟨c, f, _, hf⟩ := separates_factor E h hm hne
  let i := some c
  let j := MonoidHom.mulSingle factor i
  have hj : Function.Injective j := Pi.mulSingle_injective i
  exact ⟨(rosterEquiv E h).symm.toMonoidHom.comp (j.comp f),
    fun he => hf (hj ((rosterEquiv E h).symm.injective he))⟩

/-- The power has all homomorphisms as coordinates, including the constant
identity homomorphism. Its diagonal evaluation separates each unequal pair. -/
theorem models_iff_power (G : Type u) [Group G] :
    GroupModels E G ↔ ∃ (ι : Type u) (_ : Nonempty ι) (f : G →* (ι → roster E h)),
      Function.Injective f := by
  constructor
  · intro hm
    refine ⟨G →* roster E h, ⟨1⟩, MonoidHom.pi (fun f : G →* roster E h => f), ?_⟩
    intro x y he
    by_contra hne
    obtain ⟨f, hf⟩ := separates E h hm hne
    exact hf (congrFun he f)
  · rintro ⟨ι, _, f, hf⟩
    exact (GroupModels.pi (fun _ : ι => roster_models E h)).of_injective f hf

theorem roster_abelian_iff :
    (∀ x y : roster E h, x * y = y * x) ↔
      ∀ (G : Type u) [Group G], GroupModels E G → ∀ x y : G, x * y = y * x := by
  constructor
  · intro ha G _ hm x y
    obtain ⟨ι, _, f, hf⟩ := (models_iff_power E h G).mp hm
    apply hf
    rw [map_mul, map_mul]
    exact funext fun i => ha (f x i) (f y i)
  · exact fun ha => ha _ (roster_models E h)

end
end IUGroupPrinted
