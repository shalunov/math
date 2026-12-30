import IU13BMountPolicyCodeProjected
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

open IU13B1.RankClock IU13B1.RankClock.Rule5.Frame IU13B1.RankClock.Rule5.Frame.Uniform
namespace NodeCode
variable {Prod Raw Idx Window Free Nm Var Global q α β key : M.obj}

open Rule5.HistoryMark Rule5.Scope
variable {EncName Pool Names namedδ Par Codes FF EL ER ML MR Mk Fl Fr Bdy Sats Tower θ Sat mark : M.obj}

variable {νL : M.obj}

variable {Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par}

variable (e : Equipped a₀ Tree Subtype High Cap)

variable {σ d₁ d₂ η args : M.obj}

variable {𝓔 : ZFCModel.{0}} {ι : Inclusion M 𝓔}
variable {host : Ground M δ W Clock}
variable {enumE indexE leadE histE playE moveE labE : 𝓔.obj}
variable (ha : host.atoms = e.atoms) (hp : host.payload = e.payload) (hr : host.marks = a₀.marks)
    (ex : Expansion ι host enumE moveE indexE leadE) (tr : Track ι host moveE histE playE)
    (av : Policies.Available ι δ W enumE)
include ha hp hr ex tr av

omit ha hp hr ex av in
theorem first_label
    (abc : Current.Alphabet M κ Γ) (dk : M.mem δ κ)
    (delay : Current.Delay M D T Γ Tree)
    (live : Current.Every 𝓔 (ι.j Γ) (ι.j Tree) playE labE)
    (ht : M.mem (M.succ α) (M.succ θ)) (tree : M.mem Tree (M.app Tower (M.succ α)))
    (a : Materials M δ W θ Tower νL Pool Par) : M.mem δ α := by
  have zw := M.laws.infinity.1.1
  obtain ⟨t,tm,_⟩ := successor_word zw (Calculus.empty_map M M.omega)
  obtain ⟨s,v,_,_,vm,_,hit⟩ := host.old_node tr live (M.laws.infinity.1.2 _ zw) tm
  have z : M.mem M.empty M.two := (IU11121.Forcing.two_iff M.laws _).mpr (.inl rfl)
  have letter := (abc _).mpr ⟨_,_,_,_,z,z,z,dk,rfl⟩
  obtain ⟨v',at₀,node⟩ := one_letter delay hit vm letter
  have nt := drop_one a.ord a.lev ht tree _ node
  have at' := below_top (below_le a.ord ht (at_top _ _))
  have trans := a.lev.trans a.ord at'
  have vt := (Current.fields trans nt).2
  have code := (Current.fields trans (trans _ vt _ at₀)).2
  exact Rule5.ordinal_in_actual_rank a.ord a.lev at' a.inc.1.1
    (Current.fields trans (Current.fields trans code).2).2

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
