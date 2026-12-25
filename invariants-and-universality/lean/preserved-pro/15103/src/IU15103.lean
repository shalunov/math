import WAConstruct
import WOneAlgebra
import WAAdapters
import WGroup
import WGClass
import WGBijective
import WGroupLower

/-!
# Invariants and Universality, Theorem 15.10.3
Exact width at every infinite cardinal. The labels have cardinal ρ. The
host universe v is independent of the universe u of the labels and guests.
-/

namespace Width
universe u v
open Cardinal

/-- An algebra of dimension ρ with third layer of dimension one, its
one-block quotient, and the obstruction to all strictly smaller blocks. -/
def AlgebraConclusion (lie : Bool) (ρ : Cardinal.{u}) (k : Type u) [Field k] : Prop :=
  ∃ (A : Type u) (_add : AddCommGroup A) (_mod : Module k A)
      (m : A →ₗ[k] A →ₗ[k] A),
    Module.rank k A = ρ ∧ Law lie m ∧ ClassThree m ∧
    SharpOneAlgebra lie m ρ.ord.ToType ∧ AlgebraExclusion.{u,v} lie m ρ.ord.ToType

/-- The group statement has exact exponent, class and third-term order.
Only the guest has a prescribed exponent. -/
def GroupConclusion (ρ : Cardinal.{u}) (p : ℕ) : Prop :=
  ∃ (G : Type u) (_inst : Group G), #G = ρ ∧ Monoid.exponent G = p ∧
    Group.IsNilpotent G ∧ Group.nilpotencyClass G = 3 ∧
    Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries 2) = p ∧
    SharpOneGroup G ρ.ord.ToType ∧ GroupExclusion.{u,v} G ρ.ord.ToType

theorem algebra_width (ρ : Cardinal.{u}) (hρ : ℵ₀ ≤ ρ)
    (k : Type u) [Field k] (lie : Bool) : AlgebraConclusion.{u,v} lie ρ k := by
  let I := ρ.ord.ToType
  have : Infinite I := infinite_iff.mpr (hρ.trans_eq (mk_ord_toType ρ).symm)
  obtain ⟨m,z,hr,law,d,nz,cen,tr⟩ := paths_witness k I lie
  have hm : Law lie m := law
  have one := oneAlgebra (lie := lie) hr law cen tr
  exact ⟨Paths k I, inferInstance, inferInstance, m, hr.trans (mk_ord_toType ρ),
    hm, cubic d nz cen tr, one_algebra_basis hm one d, algebra_exclusion lie d⟩

theorem group_width (ρ : Cardinal.{u}) (hρ : ℵ₀ ≤ ρ)
    (p : ℕ) (prime : p.Prime) (hp : 3 < p) : GroupConclusion.{u,v} ρ p := by
  let I := ρ.ord.ToType
  have : Infinite I := infinite_iff.mpr (hρ.trans_eq (mk_ord_toType ρ).symm)
  have : Fact p.Prime := ⟨prime⟩
  obtain ⟨G,inst,hc,pow,one,d,ht⟩ := group_witness I p hp
  obtain ⟨ex,nil,cl,card⟩ := group_exact pow one d ht
  exact ⟨G,inst,hc.trans (mk_ord_toType ρ),ex,nil,cl,card,
    one_group_bijective hc one d,group_obstruction prime.pos pow d⟩

/-- Theorem 15.10.3. The two algebra clauses are independent of p,
and the group clause is independent of the field. -/
theorem exact_width_at_every_infinite_cardinal (ρ : Cardinal.{u}) (hρ : ℵ₀ ≤ ρ) :
    (∀ (k : Type u) [Field k], AlgebraConclusion.{u,v} true ρ k) ∧
    (∀ (k : Type u) [Field k], AlgebraConclusion.{u,v} false ρ k) ∧
    (∀ p : ℕ, p.Prime → 3 < p → GroupConclusion.{u,v} ρ p) :=
  ⟨fun k _ => algebra_width ρ hρ k true, fun k _ => algebra_width ρ hρ k false,
    group_width ρ hρ⟩

end Width
