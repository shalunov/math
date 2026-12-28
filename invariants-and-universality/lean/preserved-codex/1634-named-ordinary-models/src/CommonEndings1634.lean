import ProductRestriction1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (B : Ground M l) {a b c t i j x y z w q d e r p f g u J F X A D S O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

variable {T U : GPanel C}

variable {τ : ZFSet.{u}} (A : Continuation C τ r)

structure Synchronized (A : Continuation C τ r) (G : Set A.full.Conditions)
    (I : Set C.full.Conditions) (K : Set P.full.Conditions) : Prop where
  positive : Generic A.full G
  cohen : Generic C.full I
  plain : Generic P.full K
  graph : restrictFilter C.graph G = restrictFilter C.graph I
  lock : P.last.right K = restrictFilter P.locked (restrictFilter C.graph G)
  reals : P.last.left K = C.ending.right I
  sameGraph : val A.full G A.copy = val C.full I C.copy
  sameReals : val P.full K P.σ = val C.full I C.σ

include B v s in
theorem simultaneous [Countable ↥M] :
    ∃ G I K, Synchronized A G I K := by
  obtain ⟨R,h⟩ := product_exists A.full P.add B.space
  obtain ⟨w⟩ := A.initial
  obtain ⟨Z,z,_⟩ := countable_generic (P := R) (h.pack w (P.emptyLeft B))
  have g := (h.project (B.axioms.basic.checkFragment R).toGroundBase z).1
  obtain ⟨I,i,t,_⟩ := restrict_product B A.above h C.ending z
  obtain ⟨Q,k⟩ := product_exists P.locked P.add B.space
  obtain ⟨U,u,y,b⟩ := restrict_product B (graph_projection B (s.down B v) C) C.ending k i
  have j := transpose_generic B k P.last u
  have m := (transpose_left k P.last (G := U)).trans b
  have l := C.ending.project_eq i
  refine ⟨_,_,_,g,i,j,t.symm.trans l.symm,?_,m,?_,?_⟩
  · rw [transpose_right k P.last,y,t]
  · rw [A.finalHost.1.2.2 g,C.finalHost.1.2.2 i,l,t]
  apply ZFSet.ext
  intro x
  rw [(P.read.2.2 j).2.2,(C.read.2.2 i).2.2,m]

include B v in
theorem m3_sample [Countable ↥M] (D : FirstStages M a c t) :
    ∃ G, Generic D.full G := by
  have z := B.transitive B.bits zero_digit
  have l := D.m2.blank (cardinal_closed B.space v.first.1 v.first.2.1.1 v.first.2.1.2.1) z
  have r := D.add.blank omega_closed z
  obtain ⟨G,g,_⟩ := countable_generic (P := D.full) (D.m3.pack ⟨_,l⟩ ⟨_,r⟩)
  exact ⟨_,g⟩

end IU1634.Internal
