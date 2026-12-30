import IU13BMountPolicyInput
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

theorem Ground.previous (jw : M.mem j M.omega) :
    ∃ r : GStarRound M, Previous ι q histE moveE j r.k r.t r.u r.w ∧ GStarI q.atoms r := by
  obtain ⟨r,_,eq,_,leg,read⟩ := q.retained ex t₀ jw
  have sw := M.laws.infinity.1.2 _ jw
  obtain ⟨h,_,_,_,hn,eh,ln,_⟩ := q.round ex t₀ sw
  obtain ⟨a,d,_⟩ := read _ _ sw (at_top _ _) hn eh ln
  have data := q.scheme.mount.reads _ (q.stable.inside _ hn)
  have jh : M.mem j (M.app q.book.Length h) := ln.symm ▸ at_top _ _
  have tm := data.2.2.2.2.2.2.1 _ jh
  have kw := (data.1.2 _ jh).1
  rw [a,d] at tm
  rw [a] at kw
  refine ⟨r,⟨jw,kw,tm,⟨_,eq⟩,?_⟩,leg⟩
  intro n s nw jn sn es ls
  obtain ⟨a',d',w,_,u⟩ := read _ _ nw jn sn es ls
  exact ⟨a',d',w,u⟩

end Policies
end Arena
end IU13B1.Neeman
