import IU13BMountPolicyCodeEntryHeight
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

omit hp hr av in
theorem Equipped.selected_type (pr : Previous ι host histE moveE j k t u w) :
    M.mem u e.atoms.types ∧ M.atPair e.atoms.arity u (M.succ (M.succ k)) ∧
      M.mem u e.atoms.elastic := by
  obtain ⟨jw,_,tm,⟨l,ey⟩,_⟩ := pr
  obtain ⟨h,y,_,_,_,he,_,move,ye,_⟩ := host.round ex tr jw
  rw [he] at ye
  have eq := ι.inj _ _ (ye.trans ey.symm)
  rw [eq] at move
  obtain ⟨hh,ym,_⟩ := host.scheme.key move
  obtain ⟨r,_,_,e',_,_,rm,ut,ar,el,_⟩ := (host.scheme.mount.rows _ hh _ ym).mp move
  obtain ⟨_,p⟩ := ordered_inj (M := M) e'
  obtain ⟨t₁,u₁⟩ := ordered_inj (M := M) p
  rw [t₁] at tm
  have kn : k = r.k := M.laws.ext _ _ fun i =>
    ⟨fun ik => (pair_domain rm (tm.2 _ ik).2).1,
     fun ik => (pair_domain tm (rm.2 _ ik).2).1⟩
  rw [kn,u₁,←ha]
  exact ⟨ut,ar,el⟩

omit ha hp hr ex tr av in
theorem Equipped.read_entry (row : Realized M M.empty M.omega Tower a₀.sats e.lang e.payload Tree k X u α) :
    ∃ g, M.Map g M.omega (M.app Tower (M.succ α)) ∧ NativeRule6Tuple M Tree X k α g ∧
      typeTruth M (M.app e.lang u) (M.app a₀.sats (M.succ α)) g (M.app e.payload u) := by
  obtain ⟨_,U,Sat,C,B,g,rfl,t,s,l,p,gm,slot,truth⟩ := row
  obtain ⟨_,m⟩ := a₀.lev.1
  rw [map_at m t,map_at a₀.satMap s,map_at e.lm l,map_at e.pm p]
  exact ⟨g,gm,slots_iff.mp slot,truth⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
