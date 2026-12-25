import Bridge
import Support

open Set Filter Function EastonGround Cardinal
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.GregoryCollapse
open scoped Classical
namespace Pins
noncomputable section
universe u x
variable {X : Type x} [MeasurableSpace X] {P Q : Type u} [Preorder P] [Preorder Q]

/-- The original product test for equality of two virtual classes on possibly different forcings. -/
def HostTest (C : HostBorelCoding X) (E : Setoid X)
    (V : ℕ → ℕ → PosetRO P) (W : ℕ → ℕ → PosetRO Q) : Prop :=
  ForcesBorel (pairedName (actualPosetROIndependentProduct P Q) V W)
    {z | E.r (C.back (evenRead z)) (C.back (oddRead z))}

/-- Literal support bound using Gregory's Borel codes and the original nonempty
preorders. The cardinal estimate concerns Q itself, not its completion. -/
def HostSupports (κ : Cardinal.{u}) (E : Setoid X) :=
  ∀ (P : Type u) [Preorder P] [Nonempty P] (C : HostBorelCoding X)
    (V : ℕ → ℕ → PosetRO P), ForcesBorel V (C.code '' univ) → HostTest C E V V →
    ∃ (Q : Type u) (_ : Preorder Q) (_ : Nonempty Q), #Q ≤ κ ∧
      ∃ W : ℕ → ℕ → PosetRO Q, ForcesBorel W (C.code '' univ) ∧
        HostTest C E W W ∧ HostTest C E V W

theorem hostTest_iff (C : HostBorelCoding X) (E : Setoid X)
    (mE : MeasurableSet {p : X × X | E.r p.1 p.2})
    {V : ℕ → ℕ → PosetRO P} {W : ℕ → ℕ → PosetRO Q}
    {t : Path P → X} {s : Path Q → X}
    (ht : t =ᶠ[gen P] fun a => C.back (eval V a))
    (hs : s =ᶠ[gen Q] fun a => C.back (eval W a)) :
    HostTest C E V W ↔ Eqv E t s := by
  apply (forces_pair_iff V W C mE).trans
  unfold Eqv
  apply eventually_congr
  filter_upwards [gen_fst.eventually ht,gen_snd.eventually hs] with a h k
  rw [h,k]

variable [StandardBorelSpace X]

theorem supports_iff_host (κ : Cardinal.{u}) (E : Setoid X)
    (mE : MeasurableSet {p : X × X | E.r p.1 p.2}) :
    Supports κ E ↔ HostSupports κ E := by
  constructor
  · intro h P _ _ C V _ hv
    let t := fun a => C.back (eval V a)
    have et : t =ᶠ[gen P] fun a => C.back (eval V a) := EventuallyEq.rfl
    obtain ⟨Q,ord,ne,hQ,s,hs,hss,hts⟩ :=
      h P t ((name_eval V).comp C.backBorel) ((hostTest_iff C E mE et et).mp hv)
    obtain ⟨W,hw,es⟩ := hs.coding C
    exact ⟨Q,ord,ne,hQ,W,hw,(hostTest_iff C E mE es es).mpr hss,(hostTest_iff C E mE et es).mpr hts⟩
  · intro h P _ neP t ht htt
    let _ : Nonempty X := ⟨t ⟨fun _ => Classical.choice neP,fun _ _ _ => le_rfl⟩⟩
    let C := HostBorelCoding.make X
    obtain ⟨V,hv,et⟩ := ht.coding C
    obtain ⟨Q,ord,ne,hQ,W,_,hww,hvw⟩ := h P C V hv ((hostTest_iff C E mE et et).mpr htt)
    let s := fun a => C.back (eval W a)
    have es : s =ᶠ[gen Q] fun a => C.back (eval W a) := EventuallyEq.rfl
    exact ⟨Q,ord,ne,hQ,s,(name_eval W).comp C.backBorel,(hostTest_iff C E mE es es).mp hww,
      (hostTest_iff C E mE et es).mp hvw⟩

theorem pinned_iff_host (E : Setoid X) (mE : MeasurableSet {p : X × X | E.r p.1 p.2}) :
    Pinned.{u,x} E ↔ ∀ (P : Type u) [Preorder P] [Nonempty P] (C : HostBorelCoding X),
      HostBooleanPinnedOn C (actualPosetROIndependentProduct P P) E.r univ := by
  have meas (C : HostBorelCoding X) (x : X) : MeasurableSet {z | E.r (C.back z) x} :=
    mE.preimage (C.backBorel.prodMk measurable_const)
  constructor
  · intro h P _ _ C V _ hv
    obtain ⟨x,hx⟩ := h P _ ((name_eval V).comp C.backBorel) ((forces_pair_iff V V C mE).mp hv)
    exact ⟨x,mem_univ _,(forces_iff V (meas C x)).mpr hx⟩
  · intro h P _ neP t ht htt
    let _ : Nonempty X := ⟨t ⟨fun _ => Classical.choice neP,fun _ _ _ => le_rfl⟩⟩
    let C := HostBorelCoding.make X
    obtain ⟨V,hv,et⟩ := ht.coding C
    obtain ⟨x,_,hx⟩ := h P C V hv ((hostTest_iff C E mE et et).mpr htt)
    refine ⟨x,?_⟩
    filter_upwards [et,(forces_iff V (meas C x)).mp hx] with a ha he
    rw [ha]
    exact he

end
end Pins

#print axioms Pins.hostTest_iff
#print axioms Pins.supports_iff_host
#print axioms Pins.pinned_iff_host
