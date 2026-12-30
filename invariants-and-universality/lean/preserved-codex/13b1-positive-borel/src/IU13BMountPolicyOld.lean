import IU13BMountPolicyExpanded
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

theorem Ground.round (nw : M.mem n M.omega) :
    ∃ h y x h', M.mem h q.positions ∧ ι.j h = 𝓔.app histE (ι.j n) ∧ M.app q.book.Length h = n ∧
      M.atPair q.book.A h y ∧ ι.j y = 𝓔.app moveE (ι.j h) ∧
      M.mem x M.two ∧ ι.j x = 𝓔.app playE (ι.j n) ∧
      M.mem h' q.positions ∧ ι.j h' = 𝓔.app histE (ι.j (M.succ n)) ∧
      M.app q.raw (M.ordered (M.app q.typ (M.ordered h y)) x) = h' := by
  have iw := Current.nat_up ι nw
  have sw := Current.nat_up ι (M.laws.infinity.1.2 _ nw)
  obtain ⟨h,hn,eh⟩ := (ι.members _ _).mp (t₀.1.2 _ iw).1
  obtain ⟨h',hn',eh'⟩ := (ι.members _ _).mp (t₀.1.2 _ sw).1
  have hh := q.stable.inside _ hn
  have yh := (ι.mem _ _).mpr hh
  obtain ⟨y,ym,ey⟩ := (ι.members _ _).mp (ex.responses.2 _ yh).1
  have move := (ex.first _ yh).2.2
  rw [←ey] at move
  have leg := (ι.graph _ _ _).mp move
  have xb := (t₀.2.1.2 _ iw).1
  rw [←Current.two_check ι] at xb
  obtain ⟨x,xt,dx⟩ := (ι.members _ _).mp xb
  obtain ⟨e,step,_⟩ := ex.policy.eval ex.responses t₀ iw
  rw [←eh,lift_app ι q.stable.len hh] at e
  refine ⟨h,y,x,h',hn,eh,ι.inj _ _ e,leg,ey,xt,dx,hn',eh',?_⟩
  have k := (q.stable.keys _).mpr ⟨_,_,hh,ym,rfl⟩
  have z := (q.stable.posts.2 _ k).1
  have cell := (q.stable.inputs _).mpr ⟨_,_,z,xt,rfl⟩
  apply ι.inj
  unfold post at step
  rw [←eh,←ey,←dx,←ι.ordered,lift_app ι q.stable.posts k,←ι.ordered,
    lift_app ι q.stable.advance cell] at step
  rw [eh',ι.succ,step]

end Policies
end Arena
end IU13B1.Neeman
