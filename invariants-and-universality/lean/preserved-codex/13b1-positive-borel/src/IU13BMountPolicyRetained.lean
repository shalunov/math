import IU13BMountPolicyOldSub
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

theorem Ground.retained (jw : M.mem j M.omega) :
    ∃ r : GStarRound M, ∃ x, ι.j (IITriple M r.l r.t r.u) = 𝓔.app moveE (𝓔.app histE (ι.j j)) ∧
      ι.j x = 𝓔.app playE (ι.j j) ∧ GStarI q.atoms r ∧
      ∀ n h, M.mem n M.omega → M.mem j n → M.mem h q.positions →
        ι.j h = 𝓔.app histE (ι.j n) → M.app q.book.Length h = n →
        M.app (M.app q.book.Lens h) j = r.k ∧ M.app (M.app q.book.Words h) j = r.t ∧
        M.app (M.app q.book.Subtypes h) j = r.w ∧ M.app (M.app q.book.Inputs h) j = x ∧
        (n = M.succ j → M.app q.book.Prev h = r.u) := by
  obtain ⟨a,v,x,r,_,ha,_,vm,hv,out,_,digit,typed,_,_,entry⟩ := q.selected ex t₀ jw
  rw [ha] at out
  refine ⟨r,x,out,digit,typed,?_⟩
  intro n h nw jn hn he ln
  have mh := q.stable.inside _ hn
  have sub := q.old_sub ex t₀ nw jn hn he vm hv
  have vm' := q.stable.inside _ vm
  have lt : M.mem j (M.app q.book.Length h) := ln.symm ▸ jn
  have vl : M.app q.book.Length v = M.succ j := by
    have jw' := Current.nat_up ι (M.laws.infinity.1.2 _ jw)
    have l := (ex.policy.eval ex.responses t₀ jw').1
    rw [←hv,lift_app ι q.stable.len vm'] at l
    exact ι.inj _ _ l
  have cell := ((q.scheme.mount.decode _ vm').1.2 j (vl.symm ▸ at_top _ _)).2
  have eq := map_at (q.scheme.mount.decode _ mh).1 (sub _ cell)
  rw [entry] at eq
  obtain ⟨lens,words,types,inputs,prev⟩ := (q.scheme.mount.reads _ mh).2.2.2.2.2.2.2 _ lt
    (withRaw r x) eq
  exact ⟨lens,words,types,inputs,fun ne => prev (ln.trans ne)⟩

end Policies
end Arena
end IU13B1.Neeman
