import IU13BMountPolicyOld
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

theorem Ground.selected (nw : M.mem n M.omega) :
    ∃ h h' x, ∃ (r : GStarRound M),
      M.mem h q.positions ∧ ι.j h = 𝓔.app histE (ι.j n) ∧ M.app q.book.Length h = n ∧
      M.mem h' q.positions ∧ ι.j h' = 𝓔.app histE (ι.j (M.succ n)) ∧
      ι.j (IITriple M r.l r.t r.u) = 𝓔.app moveE (ι.j h) ∧
      M.atPair q.book.A h (IITriple M r.l r.t r.u) ∧
      ι.j x = 𝓔.app playE (ι.j n) ∧ GStarI q.atoms r ∧ M.app q.book.Prev h' = r.u ∧
      M.sub (M.app q.book.Tape h) (M.app q.book.Tape h') ∧
      M.app (M.app q.book.Tape h') n = IU13B2.Dyadic.InternalTree.Loom.packet (withRaw r x) := by
  obtain ⟨h,y,x,h',hn,he,ln,hy,ye,xb,xe,hn',he',step⟩ := q.round ex t₀ nw
  obtain ⟨r,eq,rw₀,prev,_,_,_,sub,top⟩ := q.scheme.recorded q.stable q.answers hn hy
    (q.binary.symm ▸ xb)
  rw [step] at sub prev top
  rw [ln] at top
  rw [eq] at ye hy
  exact ⟨h,h',x,r,hn,he,ln,hn',he',ye,hy,xe,rw₀,prev,sub,top⟩

end Policies
end Arena
end IU13B1.Neeman
