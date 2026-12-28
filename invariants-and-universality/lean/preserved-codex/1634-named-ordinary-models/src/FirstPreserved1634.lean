import OrdinaryCover1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t : ZFSet.{u}}
   (v : Levels M l a b c t) (D : FirstStages M a c t)
   {G : Set D.full.Conditions}

include B v in
theorem low_grid : Ranked M (prod a omega) := by
  have hi := infinite_up B.natInfinite v.first.2.1
  have w : Ranked M a :=
    ⟨v.first.1,a,v.first.1,hi,B.below_sub v.first.1 v.first.1 (fun _ y => y)⟩
  exact Ranked.product B w v.first.1 B.nat (fun _ y => y)
    (fun _ y => hi.1.1.1 _ v.first.2.1.1 _ y)

include B v in
theorem first_no_collapse (g : Generic D.full G) : NoCollapse D.full G a := by
  intro i hi σ hs hn f
  have hm := B.transitive v.first.1 hi
  obtain ⟨H,h⟩ := matrix_exists B D.full v.first.1 hm hs
  have r : Reading D.full a i σ H := ⟨h,hs,hn,v.first.1,hm⟩
  obtain ⟨X,_,s,k,e⟩ := product_cover B D.m3 v r D.m2 D.add (B.low v hi) g f.2 (low_grid B v)
  have eq : X = a := by
    apply ZFSet.ext
    intro x
    refine ⟨fun u => s u,fun u => ?_⟩
    obtain ⟨y,m,_⟩ := f.1.2 x u
    exact e x u y (pair_mem_prod.mp (f.1.1 m)).2 m
  exact v.first.2.1.2.1.2 omega v.first.2.1.1 (eq ▸ k)

include B v in
theorem first_successor (g : Generic D.full G) :
    Next (extension D.full G) omega a :=
  (successor_iff B.axioms g v.first.2.1).mpr (first_no_collapse B v D g)

include B v in
theorem first_arithmetic_remaining (g : Generic D.full G) :
    let N := extension D.full G
    (Next N omega a ∧ Next N a b ∧ Next N b c ∧ PowerSize N omega c) ↔
      NoCollapse D.full G b ∧ NoCollapse D.full G c ∧ RealIndex D.full G c :=
  (first_arithmetic B v D g).trans (and_iff_right (first_no_collapse B v D g))

end IU1634.Internal
