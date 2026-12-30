import IU13BMountPolicyFit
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

theorem Ground.initial :
    ∃ r : GStarRound M,
      Previous ι q histE moveE M.empty M.empty M.empty r.u r.w ∧
        GStarI q.atoms r ∧ r.k = M.empty ∧ r.t = M.empty ∧ M.mem r.u q.atoms.root ∧
        M.mem r.u q.atoms.types ∧ M.atPair q.atoms.arity r.u M.two := by
  have zw := M.laws.infinity.1.1
  obtain ⟨r,pr,leg⟩ := q.previous ex t₀ zw
  obtain ⟨a,eq⟩ := pr.2.2.2.1
  obtain ⟨h,y,_,_,_,he,ln,move,ye,_⟩ := q.round ex t₀ zw
  rw [he] at ye
  rw [ι.inj _ _ (ye.trans eq.symm)] at move
  obtain ⟨hh,ym,_⟩ := q.scheme.key move
  obtain ⟨v,_,vn,e,g⟩ := (q.scheme.mount.rows _ hh _ ym).mp move
  obtain ⟨_,b⟩ := ordered_inj (M := M) e
  obtain ⟨vt,vu⟩ := ordered_inj (M := M) b
  obtain ⟨_,_,vm,ut,arity,_,_,_,fits,_,_,last⟩ := g
  have ke : v.k = M.empty := M.laws.ext _ _ fun i =>
    ⟨fun ik => (vn.trans ln) ▸ (fits _ ik).1,fun ie => (M.laws.empty_spec _ ie).elim⟩
  have te : v.t = M.empty := M.laws.ext _ _ fun z => by
    constructor
    · intro p
      obtain ⟨i,ik,_⟩ := vm.1 _ p
      exact (M.laws.empty_spec _ (ke ▸ ik)).elim
    exact fun h => (M.laws.empty_spec _ h).elim
  have rk := q.fits ex t₀ pr
  have eqk : r.k = M.empty := M.laws.ext _ _ fun i =>
    ⟨rk i,fun ie => (M.laws.empty_spec _ ie).elim⟩
  have root := (last.resolve_right fun t => t.1 ke).2
  rw [ke] at arity
  have eqt := vt.trans te
  rw [eqk,eqt] at pr
  exact ⟨r,pr,leg,eqk,eqt,vu.symm ▸ root,vu.symm ▸ ut,vu.symm ▸ arity⟩

end Policies
end Arena
end IU13B1.Neeman
