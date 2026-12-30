import IU13BMountPolicyOccur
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

variable {U₁ : ZFCModel.{0}} {e : Inclusion U₁ M} {δ₀ W₁ D₁ : U₁.obj}

def Available {U M : ZFCModel.{0}} (e : Inclusion U M) (δ W : U.obj) (F : M.obj) :=
  ∀ D, Rich U δ W D → ∀ ξ, M.mem ξ M.omega →
    ∃ i k, M.mem i M.omega ∧ M.mem ξ i ∧ U.mem k δ ∧ M.atPair (e.j D) (e.j k) (M.app F i) ∧
      ∀ j, M.mem j i → M.mem (M.app F j) (e.j (U.app W k))
variable (a₀ : Nice M Clock H N L Y I Z O raw A typ act start W F ii V f)
variable (τ : Trace M M.omega M.empty M.two Clock N L ii typ raw act start G p)
include a₀ τ

theorem Nice.appearance (od : M.Ordinal δ) (r : Rising M δ D H N L Y raw A typ)
    (eqW : W = e.j (U₁.app W₁ δ₀)) (avail : Available e δ₀ W₁ F) (rich : Rich U₁ δ₀ W₁ D₁) (mw : M.mem m M.omega) :
    ∃ n i k y, M.mem n M.omega ∧ M.mem m (M.succ n) ∧ M.mem i M.omega ∧
      U₁.mem k δ₀ ∧ U₁.atPair D₁ k y ∧ e.j y = M.app F i ∧
      (∀ j, M.mem j (M.succ n) → M.mem (M.app ii (M.app G j)) (e.j (U₁.app W₁ k))) ∧
      (M.atPair A (M.app G (M.succ n)) (e.j y) →
        M.app V (M.app G (M.succ n)) = i ∧ M.app ii (M.app G (M.succ n)) = e.j y) := by
  obtain ⟨b,bw,hit⟩ := a₀.offer_time τ od r mw
  obtain ⟨i,k,iw,bi,kd,di,earlier⟩ := avail _ rich _ bw
  obtain ⟨n,nw,lt,below,realize⟩ := hit _ iw bi
  obtain ⟨y,ym,ey⟩ := (e.members _ _).mp (eqW ▸ (a₀.offers.2 _ iw).1 : M.mem (M.app F i) (e.j (U₁.app W₁ δ₀)))
  rw [←ey] at di realize
  refine ⟨n,i,k,y,nw,lt,iw,kd,(e.graph _ _ _).mp di,ey,?_,realize⟩
  intro j jn
  obtain ⟨u,ui,eq⟩ := below _ jn
  rw [eq]
  exact earlier _ ui

end Policies
end Arena
end IU13B1.Neeman
