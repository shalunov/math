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

theorem Ground.offer_round (od : M.Ordinal δ) (av : Available ι δ W enumE)
    (d : Rich M δ W D) (jw : M.mem j M.omega) :
    ∃ n h k y v, M.mem n M.omega ∧ M.mem j (M.succ n) ∧
      M.mem h q.positions ∧ ι.j h = 𝓔.app histE (ι.j (M.succ n)) ∧
      M.app q.book.Length h = M.succ n ∧
      M.mem k δ ∧ M.atPair D k y ∧ M.mem v (M.app W k) ∧
      ι.j v = 𝓔.app moveE (𝓔.app histE (ι.j n)) ∧
      (M.atPair q.book.A h y → ι.j y = 𝓔.app moveE (ι.j h)) := by
  have r := q.scheme.rising q.binary q.domainRead q.stable q.answers
  have rise := q.stable.growth ι r
  obtain ⟨n,_,k,y,nw,lt,_,kd,ky,_,prev,hit⟩ :=
    Nice.appearance ex t₀ (ord_image ι od) rise rfl av d (Current.nat_up ι jw)
  obtain ⟨m,mw,rfl⟩ := Current.nat_down ι nw
  rw [←ι.succ] at lt prev hit
  have last := prev _ ((ι.mem _ _).mpr (at_top _ _))
  obtain ⟨v,vk,ev⟩ := (ι.members _ _).mp last
  obtain ⟨h,_,_,_,hn,he,ln,_⟩ := q.round ex t₀ (M.laws.infinity.1.2 _ mw)
  refine ⟨m,h,k,y,v,mw,(ι.mem _ _).mp lt,hn,he,ln,kd,ky,vk,ev,?_⟩
  rw [←he] at hit
  exact fun p => (hit ((ι.graph _ _ _).mpr p)).2.symm

end Policies
end Arena
end IU13B1.Neeman
