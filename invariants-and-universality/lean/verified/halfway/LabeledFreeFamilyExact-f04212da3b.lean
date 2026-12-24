module
public import LabeledFreeSparseReadbackExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical Cardinal Coordinates
open Function Set Cardinal
open Coordinates LevelDivision
noncomputable section

def primeFamilyRelabel {Q X Y : Type} [AddCommGroup Q] (b : PrimeLiftFamily Q X)
    (e : (Σ p, b.index p) ↪ Y) : PrimeLiftFamily Q Y where
  index := b.index
  basis := b.basis
  lift := b.lift
  lifted := b.lifted
  label p := ⟨fun i => e ⟨p,i⟩,fun i j h => by
    have ht : (⟨p,i⟩ : Σ p, b.index p) = ⟨p,j⟩ := e.injective h
    simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using ht⟩

theorem primeFamily_label_count {Q X : Type} [AddCommGroup Q] (b : PrimeLiftFamily Q X)
    {k : Cardinal.{0}} (hk : ℵ₀ ≤ k) (hX : #X ≤ k) : #(Σ p, b.index p) ≤ k := by
  have hi : Injective (fun i : Σ p, b.index p => (i.1,b.label i.1 i.2)) := by
    rintro ⟨p,i⟩ ⟨q,j⟩ h
    have e : p=q := congrArg Prod.fst h
    subst q
    have e' : i=j := (b.label p).injective (congrArg Prod.snd h)
    rw [e']
  exact (Cardinal.mk_le_of_injective hi).trans (by
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact (mul_le_mul' (Cardinal.mk_le_aleph0.trans hk) hX).trans_eq (Cardinal.mul_eq_self hk))

theorem labeled_free_basis_exists {Q : Type} [AddCommGroup Q] {k : Cardinal.{0}}
    (hk : ℵ₀ ≤ k) (hQ : #Q ≤ k) :
    ∃ b : PrimeLiftFamily Q Q, #(Σ p, b.index p) ≤ k :=
  ⟨choosePrimeLiftFamily Q Q le_rfl, primeFamily_label_count _ hk hQ⟩

theorem labeled_free_family_lift {Q X Y : Type} [AddCommGroup Q] (hq : TorsionFreeByPositive Q)
    (b : PrimeLiftFamily Q X) (e : (Σ p, b.index p) ↪ Y)
    (m : ℕ) (hm : 0 < m) (x : Q) :
    ∃ w : ((Σ p, b.index p) →₀ ℤ),
      Finsupp.mapDomain e w = freeTruncation m hm (homToR hq (primeFamilyRelabel b e) x) ∧
      quotientMod Q m (assemble (fun i : Σ p, b.index p => b.lift i.1 i.2) w) = quotientMod Q m x :=
  labeled_free_truncation_has_lift hq (primeFamilyRelabel b e) e (fun _ _ => rfl) m hm x

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.labeled_free_family_lift
