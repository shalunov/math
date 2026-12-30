import IU13BMountPolicyEnter
import IU13BMountPolicyUnpack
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

theorem Ground.minimum (Γ : M.obj) (labE : 𝓔.obj) (o : M.Ordinal θ) (nd : M.mem ν θ)
    (root : ∀ u, M.mem u q.atoms.root ↔ M.mem u q.atoms.types ∧
      Rule5.RootRealized M M.omega M.empty M.one M.two S ν Rank Sats Lang q.atoms.arity q.payload u) :
    ∃ α j v, ∃ r : GStarRound M, M.mem α θ ∧ Previous ι q histE moveE j r.k r.t r.u r.w ∧
      GStarI q.atoms r ∧ M.Map v r.k Γ ∧ 𝓔.sub (ι.j v) labE ∧
      Realized M M.empty M.omega Rank Sats Lang q.payload S r.k v r.u α ∧
      ∀ β, M.mem β α → ¬Appears ι q Rank Sats Lang S Γ β histE labE := by
  obtain ⟨X,c⟩ := q.seen t₀ θ Rank Sats Lang S Γ labE
  have start := (c _).mpr ⟨ν,nd,rfl,q.begin_at ex t₀ Γ labE root⟩
  obtain ⟨a,ax,lo⟩ := 𝓔.laws.foundation X (fun eq => 𝓔.laws.empty_spec _ (eq ▸ start))
  obtain ⟨α,ad,rfl,h⟩ := (c _).mp ax
  obtain ⟨j,v,r,p,t,vm,vl,realize⟩ := q.unpack ex t₀ h
  exact ⟨α,j,v,r,ad,p,t,vm,vl,realize,fun β lt hit =>
    lo _ ((ι.mem _ _).mpr lt) ((c _).mpr ⟨β,o.1 _ ad _ lt,rfl,hit⟩)⟩

end Policies
end Arena
end IU13B1.Neeman
