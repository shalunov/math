module
public import JointGroupsPrimeBasicsExact

@[expose] public section
open scoped Cardinal DirectSum commutatorElement Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev PrimeCircle := ULift.{u} RationalCircle
abbrev PrimeColor (p : ℕ) := killedBy PrimeCircle.{u} p

def liftColor {p : ℕ} : killedBy RationalCircle p ≃+ PrimeColor.{u} p where
  toFun x := ⟨ULift.up x.val,mem_killedBy.mpr
    (ULift.ext (mem_killedBy.mp x.property))⟩
  invFun x := ⟨x.val.down,mem_killedBy.mpr
    (congrArg ULift.down (mem_killedBy.mp x.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem primeColor_card {p : ℕ} (hp : 0 < p) : Cardinal.mk (PrimeColor.{u} p) = p := by
  let e : PrimeColor.{u} p ≃ ULift.{u} (IntCyclic p) :=
    liftColor.symm.toEquiv.trans ((circleCyclicEquiv hp).symm.toEquiv.trans Equiv.ulift.symm)
  rw [Cardinal.mk_congr e,Cardinal.mk_uLift,intCyclic_card_of_pos hp,Cardinal.lift_natCast]

def cyclicToPrimeColor {p : ℕ} (hp : 0 < p) : IntCyclic p ≃+ PrimeColor.{u} p :=
  (circleCyclicEquiv hp).trans liftColor

theorem small_exponent_additive_embeds_color {A : Type u} [AddCommGroup A] {p : ℕ}
    (hp : p.Prime) (hA : ∀ x : A, p • x = 0) (hsize : Cardinal.mk A ≤ p) :
    ∃ f : A →+ PrimeColor.{u} p, Function.Injective f := by
  classical
  obtain ⟨I,hI,⟨e⟩⟩ := prime_cyclic_coordinates hp hA
  have hsub : Subsingleton I := by
    refine ⟨fun i j => by_contra fun hij => ?_⟩
    let J : ULift.{u} (IntCyclic p × IntCyclic p) ↪ (⨁ _ : I, IntCyclic p) :=
      ⟨fun q => DirectSum.of _ i q.down.1 + DirectSum.of _ j q.down.2,by
        intro q r h
        have h₁ := congrArg (fun s : (⨁ _ : I, IntCyclic p) => s i) h
        have h₂ := congrArg (fun s : (⨁ _ : I, IntCyclic p) => s j) h
        change ((DirectSum.of (fun _ : I => IntCyclic p) i q.down.1 +
          DirectSum.of (fun _ : I => IntCyclic p) j q.down.2 : (⨁ _ : I, IntCyclic p)) i) =
          ((DirectSum.of (fun _ : I => IntCyclic p) i r.down.1 +
          DirectSum.of (fun _ : I => IntCyclic p) j r.down.2 : (⨁ _ : I, IntCyclic p)) i) at h₁
        change ((DirectSum.of (fun _ : I => IntCyclic p) i q.down.1 +
          DirectSum.of (fun _ : I => IntCyclic p) j q.down.2 : (⨁ _ : I, IntCyclic p)) j) =
          ((DirectSum.of (fun _ : I => IntCyclic p) i r.down.1 +
          DirectSum.of (fun _ : I => IntCyclic p) j r.down.2 : (⨁ _ : I, IntCyclic p)) j) at h₂
        exact ULift.ext (Prod.ext
          (by simpa [DFinsupp.add_apply,DirectSum.of_eq_of_ne _ _ _ hij] using h₁)
          (by simpa [DFinsupp.add_apply,DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij)] using h₂))⟩
    have hle : Cardinal.mk (ULift.{u} (IntCyclic p × IntCyclic p)) ≤ (p : Cardinal.{u}) :=
      (Cardinal.mk_le_of_injective (e.injective.comp J.injective)).trans hsize
    simp only [Cardinal.mk_uLift,Cardinal.mk_prod,Cardinal.lift_id,
      intCyclic_card_of_pos hp.pos,Cardinal.lift_mul,Cardinal.lift_natCast] at hle
    have hnum : p * p ≤ p := by exact_mod_cast hle
    have ht : p < p * p := by
      have hh := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
      simpa only [mul_one] using hh
    exact ht.not_ge hnum
  by_cases h : Nonempty I
  · let i := Classical.choice h
    let v : (⨁ _ : I, IntCyclic p) →+ IntCyclic p := {
      toFun := fun x => x i
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    have hv : Function.Injective v := by
      intro x y hxy
      ext j
      rw [Subsingleton.elim j i]
      exact hxy
    let C := cyclicToPrimeColor.{u} hp.pos
    exact ⟨C.toAddMonoidHom.comp (v.comp e.symm.toAddMonoidHom),C.injective.comp (hv.comp e.symm.injective)⟩
  · let : IsEmpty I := ⟨fun i => h ⟨i⟩⟩
    refine ⟨0,fun x y _ => e.symm.injective ?_⟩
    ext j
    exact isEmptyElim j

theorem prime_group_fits_color {G : Type u} [Group G] {p : ℕ} (hp : p.Prime) (hc : ClassTwo G)
    (he : ExponentDivides p G) (hsize : Cardinal.mk (commutator G) ≤ p) :
    ∃ f : commutator G →* Multiplicative (PrimeColor.{u} p), Function.Injective f := by
  let : CommGroup (commutator G) := derivedCommGroup hc
  have hk (x : Additive (commutator G)) : p • x = 0 := Subtype.ext (he x.toMul)
  obtain ⟨f,hf⟩ := small_exponent_additive_embeds_color hp hk hsize
  exact ⟨f.toMultiplicative,hf⟩

theorem commutator_map_mem {G H : Type u} [Group G] [Group H] (f : G →* H)
    (z : commutator G) : f z.val ∈ commutator H := by
  have hin : (commutator G).map f ≤ commutator H := by
    rw [map_commutator_eq,commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  exact hin ⟨z.val,z.property,rfl⟩

def commutatorMap {G H : Type u} [Group G] [Group H] (f : G →* H) : commutator G →* commutator H :=
  (f.comp (commutator G).subtype).codRestrict _ (commutator_map_mem f)

theorem commutatorMap_injective {G H : Type u} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) : Function.Injective (commutatorMap f) :=
  fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))

theorem classTwo_of_embedding {G H : Type u} [Group G] [Group H] (f : G →* H) (hf : Function.Injective f)
    (h : ClassTwo H) : ClassTwo G := by
  intro x y z
  apply hf
  simp only [map_mul,map_commutatorElement]
  exact (h (f x) (f y) (f z)).eq

#print axioms small_exponent_additive_embeds_color
#print axioms prime_group_fits_color
end
end IU.Root.Ch17.JointGroups
