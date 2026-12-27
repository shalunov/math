import IU891SchemaCode

/-! Reverse interpretation of the two pure membership presentations of ZF.
    No expansion to a language with application or additional constants. -/
set_option autoImplicit false
noncomputable section
open InvariantsUniversality.Internal884
open IU823FO
open IU16410 (push)

namespace IU891.ReverseZF

universe u
attribute [local instance] structureOf

variable (M : Model.{u})

theorem separation (a : M.obj) (p : M.obj → Prop) (hp : FO (fun e : Unit → M.obj => p (e ()))) :
    ∃ b, ∀ x, belongs x b ↔ belongs x a ∧ p x := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨b, hb⟩ := M.separation (code φ 1 (fun _ => 0)) (table M φ) a
  exact ⟨b, fun x => (hb x).trans
    (and_congr_right' ((unit_iff φ x).trans (hφ (fun _ => x))))⟩

theorem replacement (a : M.obj) (p : M.obj → M.obj → Prop)
    (hp : FO (fun e : Bool → M.obj => p (e false) (e true)))
    (hu : ∀ x, belongs x a → ∃! y, p x y) :
    ∃ b, ∀ y, belongs y b ↔ ∃ x, belongs x a ∧ p x y := by
  obtain ⟨φ, hφ⟩ := hp
  have he (x y : M.obj) :
      (code φ 2 boolSlot).holds M.mem (push y (push x (table M φ))) ↔ p x y :=
    (bool_iff φ x y).trans (hφ (fun i => if i then y else x))
  have hu' : ∀ x, M.mem x a →
      ∃ y, (code φ 2 boolSlot).holds M.mem (push y (push x (table M φ))) ∧
        ∀ z, (code φ 2 boolSlot).holds M.mem (push z (push x (table M φ))) → z = y := by
    intro x hx
    obtain ⟨y, hy, uniq⟩ := hu x hx
    exact ⟨y, (he x y).2 hy, fun z hz => uniq z ((he x z).1 hz)⟩
  obtain ⟨b, hb⟩ := M.replacement (code φ 2 boolSlot) (table M φ) a hu'
  exact ⟨b, fun y => (hb y).trans (exists_congr fun x => and_congr_right' (he x y))⟩

theorem succ_spec (x : M.obj) : IsSucc x (M.succ x) := by
  intro z
  change M.mem z (M.sUnion (M.pair x (M.pair x x))) ↔ M.mem z x ∨ z = x
  rw [M.union_spec]
  constructor
  · rintro ⟨w, hw, hz⟩
    rcases (M.pair_spec _ _ _).mp hw with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr (((M.pair_spec _ _ _).mp hz).elim id id)
  · rintro (hz | hz)
    · exact ⟨x, (M.pair_spec _ _ _).mpr (.inl rfl), hz⟩
    · exact ⟨M.pair x x, (M.pair_spec _ _ _).mpr (.inr rfl),
        (M.pair_spec _ _ _).mpr (.inl hz)⟩

theorem succ_iff (x y : M.obj) : IsSucc x y ↔ y = M.succ x := by
  constructor
  · exact fun h => M.ext _ _ fun z => (h z).trans (succ_spec M x z).symm
  · rintro rfl
    exact succ_spec M x

theorem infinity :
    belongs M.empty M.omega ∧
    (∀ x y, belongs x M.omega → IsSucc x y → belongs y M.omega) ∧
    ∀ a, belongs M.empty a → (∀ x y, belongs x a → IsSucc x y → belongs y a) →
      Sub M.omega a := by
  refine ⟨M.infinity.1.1, ?_, ?_⟩
  · intro x y hx hy
    rw [(succ_iff M x y).mp hy]
    exact M.infinity.1.2 x hx
  · intro a ha hc
    exact M.infinity.2 a ⟨ha, fun x hx => hc x _ hx (succ_spec M x)⟩

/-- The full published class, with no global typeclass registration. -/
@[instance_reducible] def zf : @ZF M.obj (structureOf M) where
  empty := M.empty
  pair := M.pair
  join := M.sUnion
  power := M.power
  omega := M.omega
  ext := fun {x y} h => M.ext x y h
  zero := M.empty_spec
  pair_spec := fun {x y z} => M.pair_spec x y z
  join_spec := fun {x z} => M.union_spec x z
  power_spec := fun {x z} => M.power_spec x z
  infinity := infinity M
  foundation := M.foundation
  separation := separation M
  replacement := replacement M

theorem mem_eq : @belongs M.obj (structureOf M) = M.mem := rfl
theorem empty_eq : @ZF.empty M.obj (structureOf M) (zf M) = M.empty := rfl
theorem pair_eq : @ZF.pair M.obj (structureOf M) (zf M) = M.pair := rfl
theorem join_eq : @ZF.join M.obj (structureOf M) (zf M) = M.sUnion := rfl
theorem power_eq : @ZF.power M.obj (structureOf M) (zf M) = M.power := rfl
theorem omega_eq : @ZF.omega M.obj (structureOf M) (zf M) = M.omega := rfl
theorem succ_eq : @InvariantsUniversality.Internal884.succ M.obj (structureOf M) (zf M) =
    M.succ := rfl

end IU891.ReverseZF
