import HostSupport1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t : ZFSet.{u}} (P : Plain M a b c)

def WordSignal (P : Plain M a b c) (test : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop) :=
  relation P.full.carrier (prod c a) (fun p z =>
    ∃ x ∈ M, ∃ j ∈ M, z = pair x j ∧ test p x j)

include B in
theorem signals_in (v : Levels M l a b c t) :
    WordSignal P (ThinHas M) ∈ M ∧ WordSignal P (Blocked M) ∈ M := by
  have cm := B.space.prod v.third.1 v.first.1
  constructor
  · apply B.rel P.full.carrier_mem cm
    unfold ThinHas Pieces
    internal_def
    exact (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old More.new)))))))))))
  apply B.rel P.full.carrier_mem cm
  unfold Blocked Activates Pieces
  internal_def
  all_goals exact (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old More.new))))))))))))

include B in
theorem signal_read (v : Levels M l a b c t)
    {test : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} (p : P.full.Conditions)
    {x j} (u : x ∈ c) (w : j ∈ a) :
    Reports M (WordSignal P test) p.val x j ↔ test p.val x j := by
  constructor
  · rintro ⟨_,_,rfl,e⟩
    obtain ⟨_,_,_,_,_,_,t,k⟩ := rel_mem.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp t
    exact k
  have m := B.transitive v.third.1 u
  have n := B.transitive v.first.1 w
  exact fun t => ⟨_,B.space.pairing m n,rfl,rel_mem.mpr
    ⟨p.property,pair_mem_prod.mpr ⟨u,w⟩,_,m,_,n,rfl,t⟩⟩

def HostOn (M C O T p u v : ZFSet.{u}) := ∃ s ∈ M, s ∈ C ∧
  (∃ z ∈ M, z = pair u v ∧ pair z s ∈ T) ∧ pair p s ∈ O

def HostNear (M C O T p u v : ZFSet.{u}) := ∃ q ∈ M, q ∈ C ∧ pair q p ∈ O ∧ HostOn M C O T q u v

def ErrorAt (M a b C O F T L K W Z p : ZFSet.{u}) :=
  ∃ i ∈ M, ∃ j ∈ M, ∃ x ∈ M, ∃ u ∈ M, ∃ v ∈ M,
    i ∈ b ∧ j ∈ a ∧ pair i x ∈ F ∧ Reports M L p i u ∧ Reports M K p j v ∧
      ((Reports M W p x j ∧ ¬ HostNear M C O T p u v) ∨
       (Reports M Z p x j ∧ HostOn M C O T p u v))

include B in
theorem errors_in (v : Levels M l a b c t) {F T L K} (f : F ∈ M) (t : T ∈ M) (l : L ∈ M)
    (k : K ∈ M) :
    ZFSet.sep (ErrorAt M a b P.full.carrier P.full.orderCode F T L K
      (WordSignal P (ThinHas M)) (WordSignal P (Blocked M))) P.full.carrier ∈ M := by
  have w := (signals_in B P v).1
  have z := (signals_in B P v).2
  have a' := v.first.1
  have b' := v.second.1
  have pc := P.full.carrier_mem
  have po := P.full.order_mem
  apply B.sep pc
  unfold ErrorAt Reports HostNear HostOn
  internal_def

end IU1634.Internal
