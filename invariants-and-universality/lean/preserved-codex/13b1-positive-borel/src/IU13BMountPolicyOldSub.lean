import IU13BMountPolicySelected
import IU13BMountPolicyNested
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

theorem Ground.old_sub (nw : M.mem n M.omega) (jn : M.mem j n)
    (hn : M.mem h q.positions) (eh : ι.j h = 𝓔.app histE (ι.j n))
    (hp : M.mem h' q.positions) (ep : ι.j h' = 𝓔.app histE (ι.j (M.succ j))) :
    M.sub (M.app q.book.Tape h') (M.app q.book.Tape h) := by
  have tape := q.scheme.mount.tape
  have gm : 𝓔.Map histE 𝓔.omega (ι.j q.book.H) :=
    ⟨t₀.1.1,fun _ iw => ⟨ex.policy.inside _ (t₀.1.2 _ iw).1,(t₀.1.2 _ iw).2⟩⟩
  obtain ⟨T,tm,r⟩ := gstar_history_track gm (lift_map ι tape)
  have eval (i a) (iw : M.mem i M.omega) (aa : M.mem a q.positions)
      (e : ι.j a = 𝓔.app histE (ι.j i)) :
      𝓔.app T (ι.j i) = ι.j (M.app q.book.Tape a) := by
    rw [r _ (Current.nat_up ι iw),←e,lift_app ι tape (q.stable.inside _ aa)]
  have step : ∀ i, 𝓔.mem i 𝓔.omega → 𝓔.sub (𝓔.app T i) (𝓔.app T (𝓔.succ i)) := by
    intro i iw
    obtain ⟨k,kw,rfl⟩ := Current.nat_down ι iw
    obtain ⟨a,b,_,_,am,ae,_,bm,be,_,_,_,_,_,sub,_⟩ := q.selected ex t₀ kw
    rw [←ι.succ,eval _ _ kw am ae,eval _ _ (M.laws.infinity.1.2 _ kw) bm be]
    exact sub_image ι sub
  have s := later_entry tm step _ (Current.nat_up ι nw) _ ((ι.mem _ _).mpr jn)
  have sw := M.laws.infinity.1.2 _ (M.omega_ord.1 _ nw _ jn)
  rw [←ι.succ,eval _ _ sw hp ep,eval _ _ nw hn eh] at s
  exact Current.sub_back ι s

end Policies
end Arena
end IU13B1.Neeman
