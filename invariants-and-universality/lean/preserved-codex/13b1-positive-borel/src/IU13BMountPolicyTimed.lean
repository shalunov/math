import IU13BMountPolicyLocalBound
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

theorem Ground.timed (inc : Inaccessible M δ) (lev : levels M δ W)
    (av : Available ι δ W enumE) (d : Rich M δ W D) (jw : M.mem j M.omega) :
    ∃ n h k y, M.mem n M.omega ∧ M.mem j n ∧ M.mem h q.positions ∧
      ι.j h = 𝓔.app histE (ι.j n) ∧ M.app q.book.Length h = n ∧
      M.mem k δ ∧ M.atPair D k y ∧
      (∃ a, M.atPair q.atoms.domain (M.app q.book.Prev h) a ∧ M.mem a k) ∧
      (M.atPair q.book.A h y → ι.j y = 𝓔.app moveE (ι.j h)) := by
  obtain ⟨R,rich,t⟩ := guarded inc lev q.domainRead.tab d
  obtain ⟨n,h,i,y,v,nw,js,hn,eh,ln,_,iy,vi,ev,hit⟩ := q.offer_round ex t₀ inc.1.1 av rich jw
  obtain ⟨k,kd,ky,guard⟩ := t _ _ iy
  obtain ⟨a,c,_,r,_,ae,_,_,ec,out,ok,_,_,prev,_⟩ := q.selected ex t₀ nw
  rw [ae] at out
  obtain rfl := ι.inj _ _ (ev.trans out.symm)
  obtain rfl := ι.inj _ _ (ec.trans eh.symm)
  have vm := (q.scheme.key ok).2.1
  have dk := guard _ _ vi (q.domainRead.tab.2 _ vm).2
  rw [q.domainRead.read _ _ _ vm] at dk
  have pos : M.app q.book.Length c ≠ M.empty := by
    rw [ln]
    exact fun eq => M.laws.empty_spec _ (eq ▸ js)
  have md := (q.scheme.mount.reads _ (q.stable.inside _ hn)).2.2.2.2.2.1 pos
  refine ⟨M.succ n,c,k,y,M.laws.infinity.1.2 _ nw,js,hn,eh,ln,kd,ky,
    ⟨_,(q.domainRead.dom.2 _ md).2,?_⟩,hit⟩
  rw [prev]
  exact dk

end Policies
end Arena
end IU13B1.Neeman
