import IU13BMountPolicyFit
import IU13BMountPolicyTimed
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

theorem Ground.legal (pr : Previous ι q histE moveE j k t u w)
    (nw : M.mem n M.omega) (jn : M.mem j n) (hn : M.mem h q.positions)
    (eh : ι.j h = 𝓔.app histE (ι.j n)) (ln : M.app q.book.Length h = n)
    (sm : M.Map s (M.succ k) M.two) (sp : 𝓔.sub (ι.j s) playE)
    (tm : M.Map t' (M.succ k) M.omega) (pred : GStarPred M (M.succ k) k t' t)
    (ut : M.mem x q.atoms.types) (ar : M.atPair q.atoms.arity x (M.succ (M.succ (M.succ k))))
    (el : M.mem x q.atoms.elastic) (node : q.atoms.node x s t')
    (above : M.atPair q.atoms.exceeds x w) (dom : M.atPair q.atoms.domain x κ)
    (lt : ∃ a, M.atPair q.atoms.domain (M.app q.book.Prev h) a ∧ M.mem a κ) :
    M.atPair q.book.A h (IITriple M j t' x) := by
  have sub := q.fits ex t₀ pr
  have next : M.sub (M.succ k) n := by
    intro i ik
    have jk : M.mem k n := by
      rcases M.omega_ord.2.2 _ _ pr.2.1 pr.1 with e|e|e
      · exact e.symm ▸ jn
      · exact M.omega_ord.2.1 _ nw _ jn _ e
      exact (not_self M j (sub _ e)).elim
    rcases (M.mem_succ _ _).mp ik with lt'|rfl
    · exact M.omega_ord.2.1 _ nw _ jk _ lt'
    exact jk
  have compat := q.visible ex t₀ nw hn eh ln sm sp next
  have hh := q.stable.inside _ hn
  obtain ⟨lm,wm,um,xm,_⟩ := q.scheme.mount.reads _ hh
  rw [ln] at lm wm um xm
  obtain ⟨a,bv,c,_⟩ := pr.2.2.2.2 _ _ nw jn hn eh ln
  have ref : GStarNonroot M n j (M.succ k) t' x (M.app q.book.Lens h)
      (M.app q.book.Words h) (M.app q.book.Subtypes h) q.atoms.exceeds :=
    ⟨jn,k,t,w,a ▸ (lm.2 _ jn).2,bv ▸ (wm.2 _ jn).2,c ▸ (um.2 _ jn).2,pred,above⟩
  have ne : n ≠ M.empty := fun e => M.laws.empty_spec _ (e ▸ jn)
  have nz : M.succ k ≠ M.empty := fun e =>
    M.laws.empty_spec _ (e ▸ (show M.mem k (M.succ k) from at_top _ _))
  let o : GStarRound M := ⟨n,j,M.succ k,t',x,x,M.empty,s⟩
  have xb : M.mem M.empty q.atoms.X :=
    q.binary.symm ▸ (IU11121.Forcing.two_iff M.laws _).mpr (.inl rfl)
  exact (q.scheme.register o hh ln.symm pr.1
    ⟨nw,M.laws.infinity.1.2 _ pr.2.1,tm,ut,ar,el,xm,q.binary.symm ▸ sm,compat,node,
      ⟨κ,dom,.inr ⟨ne,lt⟩⟩,.inr ⟨nz,ref⟩⟩ ut xb).2

end Policies
end Arena
end IU13B1.Neeman
