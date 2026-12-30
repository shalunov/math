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

theorem Ground.unpack (hit : Appears ι q Rank Sats Lang S Γ α histE labE) :
    ∃ j v, ∃ r : GStarRound M, Previous ι q histE moveE j r.k r.t r.u r.w ∧
      GStarI q.atoms r ∧ M.Map v r.k Γ ∧ 𝓔.sub (ι.j v) labE ∧
        Realized M M.empty M.omega Rank Sats Lang q.payload S r.k v r.u α := by
  obtain ⟨h,v,hh,⟨m,mh⟩,vl,h₀,v₀,j,_,k,u,e,jw,rfl,ln,⟨l,lp,lk⟩,pr,_,vm,realize⟩ := hit
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  have len := map_at q.stable.len ln
  obtain ⟨mw,hm⟩ := pair_domain t₀.1 mh
  obtain ⟨a,am,ea⟩ := (ι.members _ _).mp hm
  have eq := ι.inj _ _ ea
  have hn : M.mem h q.positions := eq ▸ am
  have me := map_at (q.stable.lift ι).len (t₀.2.2.2 _ _ mh).1
  rw [lift_app ι q.stable.len hh,len] at me
  have he := map_at t₀.1 mh
  rw [←me] at he
  obtain ⟨r,p,typed⟩ := q.previous ex t₀ jw
  obtain ⟨kl,_,_,up⟩ := p.2.2.2.2 _ _ (M.laws.infinity.1.2 _ jw) (at_top _ _) hn he.symm len
  rw [←map_at q.scheme.mount.lens lp] at lk
  rw [map_at (q.scheme.mount.reads _ hh).1 lk] at kl
  have eu := (map_at q.scheme.mount.prev pr).symm.trans (up rfl)
  rw [kl] at vm realize
  rw [eu] at realize
  exact ⟨j,_,r,p,typed,vm,vl,realize⟩

end Policies
end Arena
end IU13B1.Neeman
