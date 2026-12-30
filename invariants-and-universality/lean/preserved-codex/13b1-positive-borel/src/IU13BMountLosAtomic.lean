import IU13BMountLosRows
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

theorem diagonal (fq : M.mem f Q) (gq : M.mem g Q)
    (mf : M.Map f κ Q) (mg : M.Map g κ Q) (bit : Bool) :
    ∃ S, M.mem S Q ∧ ∀ i, M.mem i S ↔ M.mem i κ ∧ testAt M bit (M.app f i) (M.app g i) := by
  obtain ⟨_,k⟩ := M.cartesian κ κ
  obtain ⟨W,_,test⟩ := actual_short_binary_test k
    ⟨fun _ e => e,LevyGraph.of_map mf⟩ ⟨fun _ e => e,LevyGraph.of_map mg⟩ bit
  have wq := p₀.loc.binary p₀.crit fq gq test (by
    intro i j ij
    obtain ⟨_,_,a,b,_⟩ := (row_test test).mp ij
    exact ⟨(pair_domain mf a).1,(pair_domain mg b).1⟩)
  obtain ⟨S,sq,r⟩ := p₀.loc.sep p₀.crit wq (fun X W i => graphIn M X W i i)
    (graphIn_adm M 2 4 4 (by decide) (by decide) (by decide))
  refine ⟨_,sq,?_⟩
  intro i
  rw [r]
  refine and_congr_right fun ik => ?_
  have iq := p₀.loc.trans _ p₀.crit _ ik
  rw [graphIn_iff p₀.loc.trans wq iq iq,row_test test]
  constructor
  · rintro ⟨x,y,a,b,t⟩
    rwa [map_at mf a,map_at mg b]
  exact fun t => ⟨_,_,(mf.2 _ ik).2,(mg.2 _ ik).2,t⟩

theorem atomic (hi : M.mem i n) (hj : M.mem j n) (bit : Bool)
    (d : ∀ t, M.Map t n Q → (M.mem t D ↔ testAt M bit (M.app t i) (M.app t j)))
    (b : ∀ s, M.Map s n P → (M.mem s B ↔ testAt M bit (M.app s i) (M.app s j))) :
    TruthLift M Q κ Λ E P G n D B := by
  intro C r
  have c := array.mp r
  have f := (c.family.2 _ hi).1
  have g := (c.family.2 _ hj).1
  obtain ⟨S,sq,t⟩ := diagonal p₀ f g (c.functions _ hi) (c.functions _ hj) bit
  have sk := fun x h => ((t x).mp h).1
  obtain ⟨I,si⟩ := p₀.rect.unary S sq sk
  refine ⟨_,_,⟨sq,sk,?_⟩,si,?_⟩
  · intro k ik u m q
    have a := (row c ik m).mp q
    rw [t,and_iff_right ik,d _ m,a _ hi,a _ hj]
  intro a al s m q
  have v := (seed p₀ c al m).mp q
  have w := triple_in al al al
  have k := p₀.cube.sign w (p₀.cube.unary _ _ si 0)
  have u := p₀.atomic w 0 0 (p₀.total f (c.functions _ hi) al) (p₀.total g (c.functions _ hj) al) bit
  obtain ⟨x,xk,l,z⟩ := p₀.cube.realize (p₀.cube.meet w k u) w
  rw [b _ m,←v _ hi,←v _ hj]
  exact (l.trans ((t _).trans (and_iff_right (xk 0)))).trans z.symm
end Los
end IU13B1.Neeman
