import RecordLevels1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P R : InternalForcing M} {V f r X I : ZFSet.{u}}
    (w : IsPair P V f r R) (h : Above P R)

include B w h in
theorem row_width (u : CompatibleRow R I X) :
    HomogeneousWidth P X (RecordLevels M I)
      (relation (RecordLevels M I) X (AtLevel M)) (relation P.carrier X (ActiveRecord M P.orderCode)) := by
  intro k i
  obtain ⟨a,_,_,b,rfl⟩ := mem_prod.mp i
  obtain ⟨o,_,n,y,rfl⟩ := mem_prod.mp b
  refine ⟨clashBound (n : Set ZFSet.{u}).ncard,?_⟩
  intro p S m j
  have aux (z) (e : z ∈ S) := active_decomposition w h u (j _ e).1 p
    (rel_mem.mp (j _ e).2.1).2.2 (rel_mem.mp (j _ e).2.2).2.2
  choose! Y D T eq wid entry le using aux
  apply clash_bound _ S (fun z => (D z : Set ZFSet.{u})) m
  · intro z i
    obtain ⟨_,l,t⟩ := fin_mem.mp (entry z i).bits
    refine ⟨finite_domain t,B.width_bound l y (wid _ i),?_⟩
    have v {x d} (s : pair x d ∈ D z) : x ∈ M ∧ d ∈ M := by
      have v := B.transitive (B.transitive l s) (mem_pair.mpr (.inr rfl))
      exact ⟨B.transitive v (mem_pair.mpr (.inl rfl)),B.transitive v (mem_pair.mpr (.inr rfl))⟩
    intro x d e a b
    exact (entry z i).func x (v a).1 d (v a).2 e (v b).2 a b
  intro z i t l ne
  by_contra bad
  obtain ⟨q,c,r,s⟩ := record_merge B w (entry _ i) (entry _ l) bad
  have A := (eq z i) ▸ (j z i).1
  have C := (eq t l) ▸ (j t l).1
  have b := u.2 a (Y z) (Y t) A C q c (order_mid R r (le z i)) (order_mid R s (le t l))
  exact ne ((eq _ i).trans ((pair_inj.mpr ⟨rfl,b⟩).trans (eq _ l).symm))

include B w h in
theorem record_capture (u : CompatibleRow R I X) (x : Ranked M X) (i : AtMost M omega I)
    (d : ClosedIn P) {G : Set P.Conditions} (g : Generic P G) :
    ∃ p ∈ G, ∃ Y, AtMost M omega Y ∧ Y ⊆ X ∧
      (∀ z ∈ Y, ActiveRecord M P.orderCode p.val z) ∧
      ∀ q ∈ G, ∀ z ∈ X, ActiveRecord M P.orderCode q.val z → z ∈ Y := by
  have a := B.omega_square
  have k := i.times B ((open_count B).times B (a.self B) a) a
  let T := relation (RecordLevels M I) X (AtLevel M)
  let L := relation P.carrier X (ActiveRecord M P.orderCode)
  have tm : T ∈ M := B.rel k.1 x.1 (by unfold AtLevel Width Coding; internal_def)
  have o := P.order_mem
  have lm : L ∈ M := B.rel P.carrier_mem x.1 (by unfold ActiveRecord; internal_def)
  have y : LocalVis P X (RecordLevels M I) T L := by
    refine ⟨x,k,tm,lm,?_,?_,row_width B w h u⟩
    · intro z b
      obtain ⟨v,i,f⟩ := reaches_level B w i.1 (u.1 b)
      exact ⟨_,i,rel_mem.mpr ⟨i,b,f⟩⟩
    intro p q l z a b
    obtain ⟨_,_,_,m,_,n,e,_,t,_,v,f,j⟩ := rel_mem.mp b
    exact rel_mem.mpr ⟨q.property,a,_,m,_,n,e,_,t,_,v,f,order_mid P l j⟩
  obtain ⟨p,b,Y,m,s,l,f⟩ := y.capture B d g
  exact ⟨_,b,_,m,s,fun _ a => (rel_mem.mp (l _ a)).2.2,
    fun q a _ t u => f q a _ t (rel_mem.mpr ⟨q.property,t,u⟩)⟩

end IU1634.Internal
