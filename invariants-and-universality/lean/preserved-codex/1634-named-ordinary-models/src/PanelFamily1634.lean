import PanelCriterion1634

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

def Aligned (M b D : ZFSet.{u}) :=
  (∀ p ∈ D, RegularGraph M p) ∧
    (∀ p ∈ D, ∀ q ∈ D, FrontTop M b p q ∨ FrontTop M b q p)

theorem Aligned.transfer (k : Aligned M b D)
    (l : ∀ y ∈ Y, ∃ x ∈ D, SameBase M x y) : Aligned M b Y := by
  have g {x y u v} (a : SameBase M x y) (t : SameBase M u v)
      (h : FrontTop M b x u) : FrontTop M b y v := by
    obtain ⟨_,m,_,n,z,w,f⟩ := h
    exact ⟨_,m,_,n,a.shadow z,t.shadow w,f⟩
  constructor
  · intro y m
    obtain ⟨x,t,a⟩ := l _ m
    obtain ⟨_,u,n,h⟩ := k.1 x t
    exact ⟨_,u,a.shadow n,h⟩
  intro y m v n
  obtain ⟨_,u,a⟩ := l _ m
  obtain ⟨_,w,t⟩ := l _ n
  exact (k.2 _ u _ w).imp (g a t) (g t a)

include B v s in
theorem panel_antichain (dm : D ∈ M) (h : AntichainIn C.graph D) :
    ∃ Y ∈ M, AntichainIn C.graph Y ∧ PanelFamily C Y ∧ Below M D Y ∧
      (Aligned M b D → Aligned M b Y) := by
  obtain ⟨f,fm,funct,l⟩ := pick_panels B v s dm h.1
  let Y := ZFSet.sep (fun y => ∃ x ∈ M, pair x y ∈ f) C.graph.carrier
  have ym : Y ∈ M := B.sep C.graph.carrier_mem (by internal_def)
  have src {y} (t : y ∈ Y) : ∃ x ∈ D, pair x y ∈ f := by
    obtain ⟨_,_,_,e⟩ := mem_sep.mp t
    exact ⟨_,(pair_mem_prod.mp (funct.1 e)).1,e⟩
  have sy : Y ⊆ C.graph.carrier := fun _ t => (mem_sep.mp t).1
  have eq {x y z w} (a : pair x y ∈ f) (b : pair z w ∈ f) (u : C.graph.Conditions)
      (p : pair u.val y ∈ C.graph.orderCode) (q : pair u.val w ∈ C.graph.orderCode) : x = z := by
    have i := (pair_mem_prod.mp (funct.1 a)).1
    have j := (pair_mem_prod.mp (funct.1 b)).1
    exact congrArg Subtype.val (h.2 ⟨_,h.1 i⟩ ⟨_,h.1 j⟩ i j u
      (order_mid C.graph p (l _ _ a).1) (order_mid C.graph q (l _ _ b).1))
  refine ⟨Y,ym,⟨sy,?_⟩,?_,⟨f,fm,⟨?_,funct.2⟩,?_⟩,?_⟩
  · intro y w i j u p q
    obtain ⟨_,_,a⟩ := src i
    obtain ⟨_,_,b⟩ := src j
    obtain rfl := eq a b u p q
    exact Subtype.ext (func_single funct a b)
  · intro y i
    obtain ⟨_,_,a⟩ := src i
    exact to_panel B (sy i) (l _ _ a).2.1
  · intro z m
    obtain ⟨x,i,y,j,rfl⟩ := mem_prod.mp (funct.1 m)
    exact pair_mem_prod.mpr ⟨i,mem_sep.mpr ⟨j,x,B.transitive dm i,m⟩⟩
  · intro x y w a b
    let u : C.graph.Conditions := ⟨w,(pair_mem_prod.mp (funct.1 a)).2⟩
    exact eq a b u (C.graph.refl u) (C.graph.refl u)
  intro k
  apply k.transfer
  intro y i
  obtain ⟨x,m,a⟩ := src i
  exact ⟨x,m,(l _ _ a).2.2⟩
end IU1634.Internal
