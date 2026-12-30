import IU13BMountPolicyRealized
import IU13BMountPolicyInitial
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

variable {𝓔 : ZFCModel.{0}} {ι : Inclusion M 𝓔}
variable (q : Ground M δ W Clock)

variable {enumE indexE leadE histE playE moveE labE : 𝓔.obj}
variable (ex : Expansion ι q enumE moveE indexE leadE) (t₀ : Track ι q moveE histE playE)
include ex t₀

open IU13B1.RankClock
variable {Rank Sats Lang Codes θ α β ν : M.obj}

omit ex t₀ in
def Appears (ι : Inclusion M 𝓔) (q : Ground M δ W Clock)
    (Rank Sats Lang S Γ α : M.obj) (histE labE : 𝓔.obj) :=
  ∃ h v, M.mem h q.book.H ∧ (∃ m, 𝓔.atPair histE m (ι.j h)) ∧ 𝓔.sub (ι.j v) labE ∧
    Entry M M.empty M.omega Rank Sats Lang q.payload S Γ q.book.Length q.book.Lens q.book.Prev α
      (M.ordered h v)

omit ex in
theorem Ground.seen (θ Rank Sats Lang S Γ : M.obj) (labE : 𝓔.obj) :
    ∃ X, ∀ a, 𝓔.mem a X ↔ ∃ α, M.mem α θ ∧ ι.j α = a ∧ Appears ι q Rank Sats Lang S Γ α histE labE := by
  obtain ⟨R,r⟩ := q.entries Rank Sats Lang S Γ θ
  obtain ⟨Y,w⟩ := Rule5.history_finite_words M Γ
  obtain ⟨X,c⟩ := 𝓔.cut (ι.j θ) (push histE (push (ι.j Y) (push labE (𝓔.env (ι.j R)))))
    (fun s => ∃ h v m z, 𝓔.atPair (s 1) m h ∧ 𝓔.mem v (s 2) ∧ 𝓔.sub v (s 3) ∧
      z = 𝓔.ordered h v ∧ 𝓔.atPair (s 4) (s 0) z) (by sets16410)
  refine ⟨X,fun a => (c _).trans ?_⟩
  constructor
  · rintro ⟨am,h,v,m,z,mh,vy,vl,rfl,az⟩
    obtain ⟨α,ad,rfl⟩ := (ι.members _ _).mp am
    obtain ⟨b,bm,rfl⟩ := (ι.members _ _).mp (pair_domain t₀.1 mh).2
    obtain ⟨u,_,rfl⟩ := (ι.members _ _).mp (show 𝓔.mem v (ι.j Y) from vy)
    change 𝓔.atPair (ι.j R) (ι.j α) (𝓔.ordered (ι.j b) (ι.j u)) at az
    rw [←ι.ordered,ι.graph] at az
    obtain ⟨_,_,_,_,en⟩ := (r _ _ ad).mp az
    exact ⟨α,ad,rfl,b,u,q.stable.inside _ bm,⟨m,mh⟩,vl,en⟩
  rintro ⟨α,ad,rfl,h,v,hh,⟨m,mh⟩,vl,en⟩
  have vy : M.mem v Y := by
    obtain ⟨_,_,_,_,_,_,e,_,_,_,_,_,kw,vm,_⟩ := en
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact (w _).mpr ⟨_,kw,vm⟩
  exact ⟨(ι.mem _ _).mpr ad,_,_,m,_,mh,(ι.mem _ _).mpr vy,vl,ι.ordered _ _,
    (ι.graph _ _ _).mpr ((r _ _ ad).mpr ⟨h,v,rfl,hh,en⟩)⟩

end Policies
end Arena
end IU13B1.Neeman
