import IU13BMountLosBank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}

namespace Los
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}

variable (p₀ : Plane M Q κ Λ E F H T R P G)
include p₀

theorem generated (dec : Decoder M Q κ Λ E F l r) (choices : Selects M Q κ)
    (nw : M.mem n M.omega) (u : codes M n Q U) (v : codes M n P V)
    (gen : ∀ K, Closed M n Q P U V K → M.atPair K D B) :
    TruthLift M Q κ Λ E P G n D B := by
  obtain ⟨K,k,m⟩ := actual_least_closed_family u u
  obtain ⟨L,w⟩ := relation M Q κ Λ E P G n U V K
  suffices z : Closed M n Q P U V L from ((w _ _).mp (gen L z)).2.2.2
  constructor
  · intro i j hi hj x y q
    apply (w _ _).mpr
    rcases q with ⟨d,b⟩|⟨d,b⟩
    · refine ⟨fun _ h => ((d _).mp h).1,fun _ h => ((b _).mp h).1,
        k.atoms _ _ hi hj _ _ (.inl ⟨d,d⟩),atomic p₀ hi hj true ?_ ?_⟩
      · intro t t'
        simp only [d t,and_iff_right ((u _).mpr t'),true_and,not_true_eq_false,false_and,or_false]
        exact Iff.rfl
      intro t t'
      simp only [b t,and_iff_right ((v _).mpr t'),true_and,not_true_eq_false,false_and,or_false]
      exact Iff.rfl
    refine ⟨fun _ h => ((d _).mp h).1,fun _ h => ((b _).mp h).1,
      k.atoms _ _ hi hj _ _ (.inr ⟨d,d⟩),atomic p₀ hi hj false ?_ ?_⟩
    · intro t t'
      simp only [d t,and_iff_right ((u _).mpr t'),false_and,not_false_eq_true,true_and,false_or]
      exact Iff.rfl
    intro t t'
    simp only [b t,and_iff_right ((v _).mpr t'),false_and,not_false_eq_true,true_and,false_or]
    exact Iff.rfl
  · intro x y p z t d b
    obtain ⟨_,_,e,h⟩ := (w _ _).mp p
    exact (w _ _).mpr ⟨fun _ g => ((d _).mp g).1,fun _ g => ((b _).mp g).1,
      k.neg _ _ e _ _ d d,negate p₀ u v h d b⟩
  · intro x y a c p q z t d b
    obtain ⟨xu,yv,e,h⟩ := (w _ _).mp p
    obtain ⟨_,_,f,g⟩ := (w _ _).mp q
    exact (w _ _).mpr ⟨fun _ l => xu _ ((d _).mp l).1,fun _ l => yv _ ((b _).mp l).1,
      k.conj _ _ _ _ e f _ _ d d,both p₀ h g d b⟩
  intro i hi x y p z t d b
  obtain ⟨_,_,e,h⟩ := (w _ _).mp p
  refine (w _ _).mpr ⟨?_,?_,k.some _ hi _ _ e _ _ d d,
    projection p₀ dec nw hi h (choices _ nw _ u _ ((m _ _).mp e) _ hi) d b⟩
  · intro a az
    obtain ⟨_,_,ma,_⟩ := (d _).mp az
    exact (u _).mpr ma
  intro a at'
  obtain ⟨_,_,ma,_⟩ := (b _).mp at'
  exact (v _).mpr ma
end Los
end IU13B1.Neeman
