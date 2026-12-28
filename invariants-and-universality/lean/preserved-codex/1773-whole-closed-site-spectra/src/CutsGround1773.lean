import InitialIndex
import Interior1773
import LadderRecords1773

/-! The pre-forcing objects and the explicit section use the same chosen row as the producer. No membership test is evaluated in a substitute ground. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace ClosedSites.Model.Preparation
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Shared
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open scoped Classical
variable {M N D L V T E J X Y I A R H U K a b c i p r S : ZFSet.{u}} {δ : Ordinal.{u}}
variable {Q : InternalForcing M} {G : Set Q.Conditions}
variable {P : Input M D → InternalForcing M}

structure GroundData (M D L V a b T E J X Y I A R H U K : ZFSet.{u}) : Prop where
  index : IndexData M L a b
  first : Wide b L V
  data : Data M D L V T E J X Y
  ground : JointGround M D I A R H U K
  endpoint : cut L V D = L
  bounds : ∀ p ∈ through D, Limit p → CutData M D L V a b p (cut L V p)

theorem ground_for_row (hyp : Hyp M D L) (ix : IndexData M L a b)
    (wide : Wide b L V) (d : Data M D L V T E J X Y) :
    ∃ I A R H U K, GroundData M D L V a b T E J X Y I A R H U K := by
  obtain ⟨δ,rfl⟩ := (show ∃ δ, D = ord δ from ⟨_,(rank_code hyp.cf.1).symm⟩)
  obtain ⟨I,pow⟩ := d.space.power hyp.index
  obtain ⟨A,R,Z,m⟩ := ground_maps hyp d pow
  obtain ⟨H,U,K,u⟩ := joint_ground hyp d m
  have h : Row M δ L V := ⟨d.space,d.dom,d.bound,d.ordinal,d.values,d.scale⟩
  exact ⟨I,A,R,H,U,K,ix,wide,d,u,h.last,all_cuts h ix wide⟩

theorem ground_existence (W : Space M) (hyp : Hyp M D L) (nf : ¬ Fixed M L) :
    ∃ a b V T E J X Y I A R H U K, GroundData M D L V a b T E J X Y I A R H U K := by
  obtain ⟨a,b,V,ix,hv,s,w⟩ := choose_sites W hyp nf
  obtain ⟨T,E,J,X,Y,d⟩ := Native.prepare W hyp.index hyp.bound hyp.singular.1.1.1 hv s
  exact ⟨a,b,V,T,E,J,X,Y,ground_for_row hyp ix w d⟩

theorem GroundData.ground_range (t : GroundData M D L V a b T E J X Y I A R H U K) :
    (∀ c, (∃ S : Input M D, pair S.val c ∈ R) ↔ c ∈ M ∧ ClosedCode M D c) ∧
    ∀ c ∈ A, ∃ F : System (Points D.rank c), CodedSystem M F ∧ ReadsRows K F ∧
      pair c (siteSet (unionSites F)) ∈ H ∧ pair (siteSet (unionSites F)) c ∈ R := by
  have m := t.ground.maps
  constructor
  · intro c
    rw [← m.closed]
    constructor
    · rintro ⟨_,e⟩
      exact (pair_mem_prod.mp (m.surjection.1.1 e)).2
    intro ca
    obtain ⟨s,si,sc⟩ := m.surjection.2 c ca
    exact ⟨⟨s,(m.choices.2 _).mp si⟩,sc⟩
  intro c ca
  obtain ⟨F,sys,rows,e⟩ := t.ground.rows c ca
  exact ⟨F,sys,rows,e,m.right _ _ e⟩

theorem GroundData.read (t : GroundData M D L V a b T E J X Y I A R H U K)
    (o : OrdinalSet D) (Z : GroundZF M) (gen : Generic Q G) :
    Old Z Q G K ∧ Old Z Q G H ∧ Old Z Q G R ∧
      ∀ c ∈ A, ∃ F : System (Points D.rank c), ReadsRows K F ∧
        LadderNames Z Q G F ∧ pair c (siteSet (unionSites F)) ∈ H ∧
        pair (siteSet (unionSites F)) c ∈ R := by
  have m := t.ground.maps
  refine ⟨old Z gen t.ground.graph.mem,old Z gen m.section_mem,old Z gen m.map_mem,?_⟩
  intro c ca
  obtain ⟨F,sys,rows,e⟩ := t.ground.rows c ca
  have h := (m.closed _).mp ca
  have closed : c ∈ M ∧ ClosedCode M (ord D.rank) c := by rwa [rank_code o]
  have hc : GroundClosed M (Points D.rank c) :=
    ground_code.mpr ((encode_points closed.2.1).symm ▸ closed)
  have hd : ord D.rank ∈ M := by rw [rank_code o]; exact t.data.dom
  exact ⟨F,rows,read_ladders Z gen hd hc F sys,e,m.right _ _ e⟩

end ClosedSites.Model.Preparation
end
