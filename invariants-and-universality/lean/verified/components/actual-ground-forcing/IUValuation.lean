import IUActualGroundForcing

/-!
## Valuation of ground names

Transitivity uses closure of a ground name under taking entry names, together
with transitivity of the ground set. The two evaluation identities use only
nonemptiness of the selected set of conditions. Ground membership of the
recursively constructed names is a separate model-theoretic statement.
-/

noncomputable section
namespace IUActualGroundForcing

universe u
open ZFSet

variable {M : ZFSet.{u}} (P : InternalForcing M) (G : Set P.Conditions)

theorem hereditaryName_iff (τ : ZFSet.{u}) :
    HereditaryName P τ ↔ ∀ e ∈ τ, ∃ (σ : ZFSet.{u}) (p : P.Conditions),
      e = pair σ p.val ∧ HereditaryName P σ := by
  rw [HereditaryName]
  constructor
  · intro h e he
    obtain ⟨σ, p, _, hpair, hσ⟩ := h e he
    exact ⟨σ, p, hpair, hσ⟩
  · intro h e he
    obtain ⟨σ, p, rfl, hσ⟩ := h e he
    exact ⟨σ, p, he, rfl, hσ⟩

theorem hereditary_entry {σ τ p : ZFSet.{u}} (hτ : HereditaryName P τ)
    (h : pair σ p ∈ τ) : p ∈ P.carrier ∧ σ.rank < τ.rank ∧ HereditaryName P σ := by
  obtain ⟨x, q, hpair, hx⟩ := (hereditaryName_iff P τ).mp hτ _ h
  obtain ⟨rfl, rfl⟩ := pair_inj.mp hpair
  exact ⟨q.property, child_rank h, hx⟩

theorem hereditary_child {σ τ p : ZFSet.{u}} (hτ : HereditaryName P τ)
    (h : pair σ p ∈ τ) : HereditaryName P σ :=
  (hereditary_entry P hτ h).2.2

theorem mem_extension (z : ZFSet.{u}) :
    z ∈ extension P G ↔ ∃ τ ∈ M, HereditaryName P τ ∧ z = val P G τ := by
  rw [extension, mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, a.val.property, a.property, rfl⟩
  · rintro ⟨τ, hM, hτ, rfl⟩
    exact ⟨⟨⟨τ, hM⟩, hτ⟩, rfl⟩

theorem extension_transitive {x y : ZFSet.{u}} (hy : y ∈ extension P G) (hx : x ∈ y) :
    x ∈ extension P G := by
  obtain ⟨τ, hM, hτ, rfl⟩ := (mem_extension P G y).mp hy
  obtain ⟨σ, p, h, _, rfl⟩ := (mem_val P G τ x).mp hx
  exact (mem_extension P G _).mpr ⟨σ, P.child_mem hM h, hereditary_child P hτ h, rfl⟩

theorem hereditary_checkName (x : ZFSet.{u}) : HereditaryName P (checkName P x) := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    apply (hereditaryName_iff P _).mpr
    intro e he
    obtain ⟨y, hy, p, hp, rfl⟩ := (mem_checkName P x e).mp he
    exact ⟨_, ⟨p, hp⟩, rfl, ih y hy⟩

theorem hereditary_genericName : HereditaryName P (genericName P) := by
  apply (hereditaryName_iff P _).mpr
  intro e he
  obtain ⟨p, hp, rfl⟩ := (mem_genericName P e).mp he
  exact ⟨_, ⟨p, hp⟩, rfl, hereditary_checkName P p⟩

theorem val_checkName (h : G.Nonempty) (x : ZFSet.{u}) : val P G (checkName P x) = x := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    refine ZFSet.ext fun z => ?_
    rw [mem_val]
    constructor
    · rintro ⟨σ, p, hσ, _, rfl⟩
      obtain ⟨y, hy, _, _, hpair⟩ := (mem_checkName P x _).mp hσ
      rw [(pair_inj.mp hpair).1, ih y hy]
      exact hy
    · intro hz
      obtain ⟨p, hp⟩ := h
      exact ⟨checkName P z, p, (mem_checkName P _ _).mpr ⟨z, hz, p.val, p.property, rfl⟩,
        hp, (ih z hz).symm⟩

/-- The actual ZF set of selected conditions, forgetting the subtype proofs. -/
def filterSet : ZFSet.{u} := ZFSet.range fun p : ↥G => p.val.val

theorem mem_filterSet (p : P.Conditions) : p.val ∈ filterSet P G ↔ p ∈ G := by
  rw [filterSet, mem_range]
  constructor
  · rintro ⟨q, hq⟩
    exact (Subtype.ext hq : q.val = p) ▸ q.property
  · intro hp
    exact ⟨⟨p, hp⟩, rfl⟩

theorem val_genericName (h : G.Nonempty) : val P G (genericName P) = filterSet P G := by
  refine ZFSet.ext fun z => ?_
  rw [mem_val, filterSet, mem_range]
  constructor
  · rintro ⟨σ, p, hσ, hp, rfl⟩
    obtain ⟨q, _, he⟩ := (mem_genericName P _).mp hσ
    obtain ⟨hs, hq⟩ := pair_inj.mp he
    exact ⟨⟨p, hp⟩, by rw [hs, val_checkName P G h, hq]⟩
  · rintro ⟨p, rfl⟩
    exact ⟨checkName P p.val.val, p.val, (mem_genericName P _).mpr
      ⟨p.val.val, p.val.property, rfl⟩, p.property, (val_checkName P G h _).symm⟩

end IUActualGroundForcing
