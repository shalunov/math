import IU13BMountPolicyIssuance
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

omit ex in
theorem Ground.old_node (live : Current.Every 𝓔 (ι.j Γ) (ι.j S) playE labE)
    (kw : M.mem k M.omega) (tm : M.Map t k M.omega) :
    ∃ s v, M.Map s k M.two ∧ 𝓔.sub (ι.j s) playE ∧ M.Map v k Γ ∧
      𝓔.sub (ι.j v) labE ∧ M.mem (M.ordered (M.ordered s t) v) S := by
  have iw := Current.nat_up ι kw
  obtain ⟨s,sm,sp⟩ := actual_typed_raw_prefix t₀.2.1 iw
  obtain ⟨v,vm,vp⟩ := actual_typed_raw_prefix live.1 iw
  have te := lift_map ι tm
  rw [ι.natural] at te
  have hit := live.2 _ _ _ _ iw sm sp te vm vp
  rw [←Current.two_check ι] at sm
  obtain ⟨s₀,a,rfl⟩ := inclusion_finite_map_old ι kw sm
  obtain ⟨v₀,b,rfl⟩ := inclusion_finite_map_old ι kw vm
  rw [←ι.ordered,←ι.ordered,ι.mem] at hit
  exact ⟨s₀,v₀,a,sp,b,vp,hit⟩

omit ex t₀ in
theorem successor_word (kw : M.mem k M.omega) (tm : M.Map t k M.omega) :
    ∃ t', M.Map t' (M.succ k) M.omega ∧ GStarPred M (M.succ k) k t' t := by
  obtain ⟨v,vm,sub,_⟩ := levy_extend_domain tm
    (show M.sub k (M.succ k) from fun _ h => (M.mem_succ _ _).mpr (.inl h)) M.laws.infinity.1.1
  exact ⟨v,vm,kw,rfl,tm,fun i ik => (map_at vm (sub _ (tm.2 _ ik).2)).symm⟩

end Policies
end Arena
end IU13B1.Neeman
