import IU13BMountPolicyOccurs
import IU13BMountPolicyPrefix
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
omit ex in
theorem Ground.current (live : Current.Every 𝓔 (ι.j Γ) (ι.j S) playE labE)
    (pr : Previous ι q histE moveE j k t u w)
    (tr : M.isTrans U) (su : M.mem S U) (bu : M.mem a U) :
    ∃ s t' v g, M.Map s (M.succ k) M.two ∧ 𝓔.sub (ι.j s) playE ∧
      M.Map t' (M.succ k) M.omega ∧ GStarPred M (M.succ k) k t' t ∧
      M.Map v (M.succ k) Γ ∧ 𝓔.sub (ι.j v) labE ∧ M.Map g M.omega U ∧
      NativeRule6Tuple M S v (M.succ k) a g ∧ Current.NodeAt M (M.succ k) s t' g ∧
      ∀ i, M.mem i M.omega → ¬M.mem i (M.succ (M.succ (M.succ k))) → M.atPair g i S := by
  obtain ⟨t',tm,e⟩ := successor_word pr.2.1 pr.2.2.1
  have kw := M.laws.infinity.1.2 _ pr.2.1
  obtain ⟨s,v,sm,sp,vm,vl,hit⟩ := q.old_node t₀ live kw tm
  have vu := (Current.fields tr (tr _ su _ hit)).2
  have pairs (i) (ik : M.mem i (M.succ k)) := tr _ vu _ (vm.2 _ ik).2
  obtain ⟨g,gm,tu,pad⟩ := native_rule6_assignment_with_padding kw vm (fun _ h => h) su pairs bu su
  exact ⟨s,t',v,g,sm,sp,tm,e,vm,vl,gm,tu,(Current.node_iff vm gm tu).mpr hit,pad⟩

end Policies
end Arena
end IU13B1.Neeman
