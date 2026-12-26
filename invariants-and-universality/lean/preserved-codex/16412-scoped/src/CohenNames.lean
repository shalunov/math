import IU1637Cohen

/-!
The subset count used in §16.4.12, Boundary-of-Universality.tex:3806.
The ambient types and cardinals in the application are those of the extension.
The data below specify the part of the §16.4.10 forcing interpretation used
here. This file does not construct that interpretation or prove consistency.
-/

set_option autoImplicit false
set_option warningAsError true

universe u
namespace InvariantsUniversality.CohenSpectrum
open scoped Ordinal
open Cardinal Order Set IU1637Cohen EastonGround

/-- Old sets, their old power sets, and their ground cardinalities.
The power set in GCH is the old one. This does not impose CH in the extension. -/
structure GroundTrace where
  old : Type u → Prop
  subsets : (X : Type u) → Set (Set X)
  card : Type u → Cardinal.{u}
  prod : ∀ {X Y : Type u}, old X → old Y → old (X × Y)
  powers : ∀ {X : Type u}, old X → old ↥(subsets X)
  gch : ∀ {X : Type u}, old X → ℵ₀ ≤ card X → card ↥(subsets X) = succ (card X)

/-- A Boolean name for a subset, with its ground membership relation.
Each truth value lives in the published regular-open completion. -/
abbrev SubsetName (V : GroundTrace.{u}) (X P : Type u) [Preorder P] :=
  {B : X → PosetRO P // {a : X × P | a.2 ∈ roSet (B a.1)} ∈ V.subsets (X × P)}

/-- The generic filter, cardinal preservation and the name/truth lemma
for subsets of old sets. No bound for a new power set is an input. -/
structure GenericExtension (V : GroundTrace.{u}) (P : Type u) [Preorder P] where
  oldP : V.old P
  preserved : ∀ {X : Type u}, V.old X → V.card X = #X
  G : Set P
  nonempty : G.Nonempty
  upward : IsUpperSet G
  directed : DirectedOn (· ≥ ·) G
  generic : ∀ D ∈ V.subsets P, (∀ p, ∃ q ≤ p, q ∈ D) → (D ∩ G).Nonempty
  truth : ∀ {X : Type u}, V.old X → ∀ s : Set X, ∃ τ : SubsetName V X P,
    ∀ x, x ∈ s ↔ ∃ p ∈ G, condition p ≤ τ.val x

/-- The particular ground and generic extension of §16.4.10.
Cardinal preservation and the continuum computation belong to that producer. -/
structure CohenExtension (K : Cardinal.{u}) where
  V : GroundTrace.{u}
  forcing : GenericExtension V (AddPoset ℵ₀ K)
  oldK : V.old (Carrier K)
  hK : K = ℵ_ ω₁
  continuum : K = 2 ^ ℵ₀

section Count
variable {V : GroundTrace.{u}} {P X : Type u} [Preorder P]

/-- The whole family of ground Boolean names injects into the old
power set of the product, independently of any generic filter. -/
theorem subsetName_count (V : GroundTrace.{u}) (X P : Type u) [Preorder P] :
    #(SubsetName V X P) ≤ #(V.subsets (X × P)) := by
  let code (τ : SubsetName V X P) : V.subsets (X × P) := ⟨_, τ.property⟩
  apply mk_le_of_injective (f := code)
  intro τ σ he
  apply Subtype.ext
  funext x
  apply Heyting.Regular.coe_injective
  apply SetLike.ext
  intro p
  exact Set.ext_iff.mp (congrArg Subtype.val he) (x, p)

/-- Every subset of an old set is the evaluation of a ground name.
No single condition need decide the whole set. -/
theorem GenericExtension.subset_count (E : GenericExtension V P) (hx : V.old X) :
    2 ^ #X ≤ #(V.subsets (X × P)) := by
  let read (τ : SubsetName V X P) : Set X := {x | ∃ p ∈ E.G, condition p ≤ τ.val x}
  have onto : Function.Surjective read := by
    intro s
    obtain ⟨τ, hτ⟩ := E.truth hx s
    exact ⟨τ, Set.ext (fun x => (hτ x).symm)⟩
  rw [← Cardinal.mk_set]
  exact (mk_le_of_surjective onto).trans (subsetName_count V X P)

/-- Ground GCH applied to the product, followed by preservation of its
cardinality and that of its ground power set. -/
theorem GenericExtension.subset_bound (E : GenericExtension V P)
    (hx : V.old X) (hinf : ℵ₀ ≤ #X) (hp : #P ≤ #X) :
    2 ^ #X ≤ succ #X := by
  have hprod := V.prod hx E.oldP
  have hsize : V.card (X × P) = #X := by
    rw [E.preserved hprod, mk_prod, lift_id, lift_id]
    exact mul_eq_left hinf hp (mk_ne_zero_iff.mpr ⟨E.nonempty.choose⟩)
  have hgch := V.gch hprod (hinf.trans_eq hsize.symm)
  rw [E.preserved (V.powers hprod), hsize] at hgch
  exact (E.subset_count hx).trans_eq hgch

end Count

/-- The finite functional graphs of the published Add(ω,K) inject into
finite subsets of K × ω × 2. -/
theorem addPoset_le {K : Cardinal.{u}} (h : ℵ₀ ≤ K) : #(AddPoset ℵ₀ K) ≤ K := by
  classical
  let A := (Carrier K × Carrier ℵ₀) × Bool
  have hA : #A = K := by
    simp only [A, Carrier, mk_prod, lift_uzero, lift_id, mk_ord_toType, mk_bool, lift_two]
    rw [mul_eq_left h h aleph0_ne_zero]
    exact mul_eq_left h ((natCast_lt_aleph0 (n := 2)).le.trans h) two_ne_zero
  have : Infinite A := aleph0_le_mk_iff.mp (h.trans_eq hA.symm)
  have fin (p : AddPoset ℵ₀ K) : p.graph.Finite := by
    have hd : (dom p).Finite := lt_aleph0_iff_set_finite.mp p.small
    exact (hd.prod (finite_univ : (univ : Set Bool).Finite)).subset
      (fun a ha => ⟨⟨a, ha, rfl⟩, mem_univ _⟩)
  let code (p : AddPoset ℵ₀ K) : Finset A := (fin p).toFinset
  have hi : Function.Injective code := by
    intro p q he
    apply graph_ext
    ext a
    change (fin p).toFinset = (fin q).toFinset at he
    rw [← (fin p).mem_toFinset, ← (fin q).mem_toFinset, he]
  exact (mk_le_of_injective hi).trans_eq ((mk_finset_of_infinite A).trans hA)

namespace CohenExtension
variable {K lam : Cardinal.{u}} (E : CohenExtension K)
include E

/-- Old names for subsets of K suffice simultaneously for all λ ≤ K. -/
theorem two_power_le (h : lam ≤ K) : 2 ^ lam ≤ succ K := by
  have hK : ℵ₀ ≤ K := E.hK.symm ▸ aleph0_le_aleph _
  have hsize : #(Carrier K) = K := mk_ord_toType _
  have b := E.forcing.subset_bound E.oldK (hK.trans_eq hsize.symm)
    ((addPoset_le hK).trans_eq hsize.symm)
  rw [hsize] at b
  exact (power_le_power_left two_ne_zero h).trans b

/-- The reverse inequality uses König's theorem and the continuum value
of §16.4.10. The endpoint λ = K is included. -/
theorem two_power_eq (hcf : K.ord.cof = ℵ₁) (hlo : ℵ_ 2 ≤ lam) (h : lam ≤ K) :
    2 ^ lam = succ K := by
  have h1 : ℵ₁ ≤ lam := (aleph_le_aleph.mpr one_le_two).trans hlo
  have h0 := aleph0_lt_aleph_one.le.trans h1
  apply le_antisymm (E.two_power_le h)
  apply succ_le_iff.mpr
  refine lt_of_le_of_ne (E.continuum.trans_le (power_le_power_left two_ne_zero h0)) ?_
  intro he
  have hgt := lt_cof_ord_power h0 one_lt_two
  rw [← he, hcf] at hgt
  exact hgt.not_ge h1

end CohenExtension

#print axioms subsetName_count
#print axioms GenericExtension.subset_count
#print axioms GenericExtension.subset_bound
#print axioms addPoset_le
#print axioms CohenExtension.two_power_le
#print axioms CohenExtension.two_power_eq

end InvariantsUniversality.CohenSpectrum
