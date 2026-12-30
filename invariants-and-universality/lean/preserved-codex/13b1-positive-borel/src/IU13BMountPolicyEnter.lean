import IU13BMountPolicySeen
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

theorem Ground.enter (pr : Previous ι q histE moveE j k t u w)
    (vm : M.Map V k Γ) (vl : 𝓔.sub (ι.j V) labE)
    (realize : Realized M M.empty M.omega Rank Sats Lang q.payload S k V u α) :
    Appears ι q Rank Sats Lang S Γ α histE labE := by
  have sw := M.laws.infinity.1.2 _ pr.1
  obtain ⟨h,_,_,_,hn,eh,ln,_⟩ := q.round ex t₀ sw
  have hh := q.stable.inside _ hn
  have lm := (q.scheme.mount.reads _ hh).1
  obtain ⟨kl,_,_,up⟩ := pr.2.2.2.2 _ _ sw (at_top _ _) hn eh ln
  have ptr : M.mem j (M.app q.book.Length h) := ln.symm ▸ at_top _ _
  have entry : 𝓔.atPair histE (ι.j (M.succ j)) (ι.j h) := by
    rw [eh]
    exact (t₀.1.2 _ (Current.nat_up ι sw)).2
  exact ⟨h,V,hh,⟨_,entry⟩,vl,h,V,j,_,k,u,rfl,pr.1,rfl,
    ln ▸ (q.stable.len.2 _ hh).2,⟨_,(q.scheme.mount.lens.2 _ hh).2,kl ▸ (lm.2 _ ptr).2⟩,
    up rfl ▸ (q.scheme.mount.prev.2 _ hh).2,pr.2.1,vm,realize⟩

theorem Ground.begin_at (Γ : M.obj) (labE : 𝓔.obj)
    (root : ∀ u, M.mem u q.atoms.root ↔ M.mem u q.atoms.types ∧
      Rule5.RootRealized M M.omega M.empty M.one M.two S ν Rank Sats Lang q.atoms.arity q.payload u) :
    Appears ι q Rank Sats Lang S Γ ν histE labE := by
  obtain ⟨r,p,_,_,_,rt,_⟩ := q.initial ex t₀
  obtain ⟨_,_,_,_,_,_,_,e,rk,st,lm,pm,_,gm,tree,top,truth⟩ := (root _).mp rt
  have sub : 𝓔.sub (ι.j M.empty) labE := by
    rw [ι.zero]
    exact fun _ h => (𝓔.laws.empty_spec _ h).elim
  exact q.enter ex t₀ p (Calculus.empty_map M Γ) sub
    ⟨_,_,_,_,_,_,e,rk,st,lm,pm,gm,slots_iff.mpr
      ⟨tree,fun _ _ h => (M.laws.empty_spec _ h).elim,top⟩,truth⟩

end Policies
end Arena
end IU13B1.Neeman
