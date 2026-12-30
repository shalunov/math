import IU13BMountPolicyLegal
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

theorem Ground.new_record (nw : M.mem n M.omega)
    (tm : M.Map t k M.omega)
    (choice : ι.j (IITriple M j t u) = 𝓔.app moveE (𝓔.app histE (ι.j n))) :
    ∃ r : GStarRound M, Previous ι q histE moveE n k t u r.w ∧
      GStarI q.atoms r ∧ r.t = t ∧ r.k = k ∧ r.u = u := by
  obtain ⟨r,pr,typed⟩ := q.previous ex t₀ nw
  obtain ⟨l,e⟩ := pr.2.2.2.1
  have eq := ι.inj _ _ (e.trans choice.symm)
  obtain ⟨_,d⟩ := ordered_inj (M := M) eq
  obtain ⟨rt,ru⟩ := ordered_inj (M := M) d
  have t₀' := pr.2.2.1
  rw [rt] at t₀'
  have rk : r.k = k := M.laws.ext _ _ fun i => ⟨fun h => (pair_domain tm (t₀'.2 _ h).2).1,
    fun h => (pair_domain t₀' (tm.2 _ h).2).1⟩
  rw [rk,rt,ru] at pr
  exact ⟨r,pr,typed,rt,rk,ru⟩

end Policies
end Arena
end IU13B1.Neeman
