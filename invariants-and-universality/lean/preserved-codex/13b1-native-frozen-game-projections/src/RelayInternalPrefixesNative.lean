import CohenModel
set_option autoImplicit false
set_option warningAsError true

open IU16410
namespace IU13B2.Dyadic.InternalTree.Loom

/-- The internal set of bits set to one, restricted to the actual
model-internal length. No use is made of an external natural index. -/
def InternalPrefix (V : ZFCModel.{0}) (n x a : V.obj) : Prop :=
  ∀ j, V.mem j a ↔ V.mem j n ∧ V.mem j x

theorem InternalPrefix.exists_unique (V : ZFCModel.{0}) (n x : V.obj) :
    ∃ a, InternalPrefix V n x a ∧ ∀ a', InternalPrefix V n x a' → a' = a := by
  obtain ⟨a,h⟩ := V.laws.separation (.mem 0 1) (fun _ => x) n
  have p : InternalPrefix V n x a := h
  exact ⟨a, p, fun a' q => V.laws.ext _ _ (fun j => (q j).trans (p j).symm)⟩

theorem InternalPrefix.eq_iff {V : ZFCModel.{0}} {n x y a b : V.obj}
    (h : InternalPrefix V n x a) (k : InternalPrefix V n y b) :
    a = b ↔ ∀ j, V.mem j n → (V.mem j x ↔ V.mem j y) := by
  constructor
  · rintro rfl j jn
    exact (and_iff_right jn).symm.trans ((h j).symm.trans ((k j).trans (and_iff_right jn)))
  · intro w
    apply V.laws.ext
    intro j
    exact (h j).trans ((and_congr_right (w j)).trans (k j).symm)

theorem InternalPrefix.real {V : ZFCModel.{0}} {n x a : V.obj}
    (h : InternalPrefix V n x a) (m : V.sub n V.omega) :
    V.mem a (V.power V.omega) :=
  (V.laws.power_spec _ _).mpr (fun j p => m j ((h j).mp p).1)

/-- Every possible opponent prefix has a canonical legal real continuation,
namely the very same bit set padded with zeros. -/
theorem InternalPrefix.zero_completion {V : ZFCModel.{0}} {n a : V.obj}
    (h : V.sub a n) (m : V.sub n V.omega) :
    V.mem a (V.power V.omega) ∧ InternalPrefix V n a a := by
  refine ⟨(V.laws.power_spec _ _).mpr (fun j p => m j (h j p)), ?_⟩
  exact fun j => ⟨fun p => ⟨h j p,p⟩, And.right⟩

end IU13B2.Dyadic.InternalTree.Loom
