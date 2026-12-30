import IU13BMountPolicyPrior
import IU13BMountPolicyOfferRound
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

theorem local_bound (inc : Inaccessible M δ) (lev : levels M δ W)
    (dm : M.Map D Y δ) (kd : M.mem k δ) :
    ∃ c, M.mem c δ ∧ ∀ y d, M.mem y (M.app W k) → M.atPair D y d → M.mem d c := by
  obtain ⟨R,r⟩ := M.relate (M.app W k) δ (M.env D)
    (fun s => ∀ d, M.atPair (s 2) (s 0) d → s 1 = d) (by sets16410)
  change M.Rel (M.app W k) δ R (fun y a => ∀ d, M.atPair D y d → a = d) at r
  obtain ⟨f,fm,t⟩ := select r fun y _ => by
    by_cases h : M.mem y Y
    · exact ⟨_,(dm.2 _ h).1,fun _ p => map_at dm p⟩
    exact ⟨_,inc.2.1,fun _ p => (h (pair_domain dm p).1).elim⟩
  obtain ⟨c,cd,u⟩ := small_bound inc (inaccessible_rank_stages_small inc lev kd) fm
  refine ⟨c,cd,?_⟩
  intro y d ym p
  rw [← t _ ym _ p]
  exact u _ ym

def Guards (M : ZFCModel.{0}) (δ W D R i y : M.obj) :=
  ∃ A k, M.atPair W i A ∧ M.mem k δ ∧ M.atPair R k y ∧
    ∀ v d, M.mem v A → M.atPair D v d → M.mem d k

theorem guarded (inc : Inaccessible M δ) (lev : levels M δ W)
    (dm : M.Map D Y δ) (rich : Rich M δ W R) :
    ∃ U, Rich M δ W U ∧ ∀ i y, M.atPair U i y →
      ∃ k, M.mem k δ ∧ M.atPair R k y ∧
        ∀ v d, M.mem v (M.app W i) → M.atPair D v d → M.mem d k := by
  obtain ⟨U,r⟩ := M.relate δ (M.app W δ) (push δ (push W (push D (M.env R))))
    (fun s => Guards M (s 2) (s 3) (s 4) (s 5) (s 0) (s 1)) (by unfold Guards; sets16410)
  change M.Rel δ (M.app W δ) U (Guards M δ W D R) at r
  obtain ⟨_,tab⟩ := lev.1
  refine ⟨U,?_,?_⟩
  · intro b bd
    obtain ⟨i,hd,bi⟩ := larger (show M.InfiniteCard δ from ⟨inc.1,.inr inc.2.1⟩) bd
    obtain ⟨c,cd,u⟩ := local_bound inc lev dm hd
    obtain ⟨k,y,kd,ck,ym,ky⟩ := rich _ cd
    exact ⟨i,y,hd,bi,ym,(r.2 _ _ hd ym).mpr ⟨_,k,(tab.2 _ (below_top hd)).2,kd,ky,
      fun v d vm p => inc.1.1.2.1 _ kd _ ck _ (u v d vm p)⟩⟩
  intro i y iy
  obtain ⟨_,_,hd,ym,e⟩ := r.1 _ iy
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  obtain ⟨A,k,wa,kd,ky,t⟩ := (r.2 _ _ hd ym).mp iy
  rw [map_at tab wa]
  exact ⟨k,kd,ky,t⟩

end Policies
end Arena
end IU13B1.Neeman
