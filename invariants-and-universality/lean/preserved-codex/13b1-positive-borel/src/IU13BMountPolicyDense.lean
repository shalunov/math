import IU13BMountPolicyOfferBound
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

def Rich (M : ZFCModel.{0}) (δ W D : M.obj) :=
  ∀ b, M.mem b δ → ∃ k y, M.mem k δ ∧ M.mem b k ∧ M.mem y (M.app W δ) ∧ M.atPair D k y

def Candidate (M : ZFCModel.{0}) (ω δ W D ρ ξ p : M.obj) :=
  ∃ i k y a z, M.mem i ω ∧ M.mem ξ i ∧ M.mem k δ ∧ M.atPair W k z ∧ M.atPair D k y ∧
    M.atPair p i a ∧ M.atPair ρ a y ∧
      ∀ j, M.mem j i → ∃ d x, M.atPair p j d ∧ M.atPair ρ d x ∧ M.mem x z
open IU16410.CohenRealization IU13B1.RankClock
variable {ρ D₀ ξ θ η : M.obj} {𝒢 : Set M.obj}
variable (inc : Inaccessible M δ) (lev : levels M δ W) (mρ : M.Map ρ δ (M.app W δ))
include inc lev mρ
variable (onto : M.Onto ρ δ (M.app W δ)) (rich : Rich M δ W D)
include onto rich

theorem dense_offers (xw : M.mem ξ M.omega) :
    ∃ R, (∀ p, M.mem p R ↔ LevyCondition M δ p ∧ Candidate M M.omega δ W D ρ ξ p) ∧
      ∀ p, (levyOrder M δ).valid p →
        ∃ q, M.mem q R ∧ IU11121.Forcing.Refines (levyOrder M δ) q p := by
  let P := levyPresentation M δ
  obtain ⟨R,r⟩ := M.cut P.carrier (push M.omega (push δ (push W (push D (push ρ (M.env ξ))))))
    (fun s => Candidate M (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 0)) (by unfold Candidate; sets16410)
  have rc (p) : M.mem p R ↔ LevyCondition M δ p ∧ Candidate M M.omega δ W D ρ ξ p :=
    (r _).trans (and_congr (P.valid _) Iff.rfl)
  refine ⟨R,rc,?_⟩
  intro p hp
  obtain ⟨_,c,dense⟩ := levy_domain_dense M δ ξ M.omega xw inc.2.1
  obtain ⟨s,u,_,_,sp⟩ := dense _ hp
  obtain ⟨⟨n,nw,ns⟩,_,_,edge⟩ := (c _).mp u
  have xn := (pair_domain ns.map edge).1
  obtain ⟨b,bd,t⟩ := earlier_bound inc lev mρ ns.map nw
  obtain ⟨k,y,kd,bk,yw,ky⟩ := rich _ bd
  obtain ⟨a,ad,rfl⟩ := onto _ yw
  have sub : M.sub n (M.succ n) := fun _ h => (M.mem_succ _ _).mpr (.inl h)
  obtain ⟨q,qm,sq,d⟩ := levy_extend_domain ns.map sub ad
  have ok : LevyCondition M δ q := ⟨_,M.laws.infinity.1.2 _ nw,LevyGraph.of_map qm⟩
  obtain ⟨_,table⟩ := lev.1
  refine ⟨q,(rc _).mpr ⟨ok,n,k,_,a,_,nw,xn,kd,(table.2 _ (below_top kd)).2,ky,
    d _ (at_top _ _) (not_self M _),(mρ.2 _ ad).2,?_⟩,ok,hp,fun _ h => sq _ (sp _ h)⟩
  intro j jn
  obtain ⟨jd,js⟩ := ns.map.2 _ jn
  exact ⟨_,_,sq _ js,(mρ.2 _ jd).2,lev.mono inc.1.1 (below_top kd) bk _ (t _ jn)⟩

end Policies
end Arena
end IU13B1.Neeman
