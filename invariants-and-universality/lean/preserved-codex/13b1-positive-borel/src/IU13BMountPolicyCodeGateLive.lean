import IU13BMountPolicyCodeGateDescent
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

variable {e : Equipped a₀ Tree Subtype High Cap}
variable {νH : M.obj} (gate : Gate e νH E)

variable {σ d₁ d₂ η args : M.obj}

variable {𝓔 : ZFCModel.{0}} {ι : Inclusion M 𝓔}
variable {host : Ground M δ W Clock}
variable {enumE indexE leadE histE playE moveE labE : 𝓔.obj}
variable (ha : host.atoms = OfferedAt e A E) (hp : host.payload = e.payload) (hr : host.marks = a₀.marks)
    (ex : Expansion ι host enumE moveE indexE leadE) (tr : Track ι host moveE histE playE)
    (av : Policies.Available ι δ W enumE)
include gate ha hp hr ex tr av
omit hp hr av in
theorem Gate.active (pr : Previous ι host histE moveE j k t u w) :
    M.mem u e.atoms.types ∧ M.atPair e.atoms.arity u (M.succ (M.succ k)) ∧
      ExactAt e νH u := by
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
  rw [kn,u₁]
  rw [ha] at ut ar el
  exact ⟨ut,ar,((gate.accepts _).mp el).2⟩


omit ex tr av in
theorem Gate.excludes (wood : Woodin M δ) (seven : RuleSeven e)
    (choices : Choices e A) (abc : Current.Alphabet M κ Γ) (dk : M.mem δ κ)
    (delay : Current.Delay M D T Γ Tree) (empty : M.mem (Policies.blank M) Tree)
    (av : Policies.Available ι δ W enumE) : ¬ ExpandedLive ι host Γ Tree enumE := by
  rintro ⟨ii,V,f,histE,playE,labE,ex,tr,live⟩
  have nd := below_le a₀.ord a₀.anchor (at_top _ _)
  obtain ⟨α,j,X,r,ad,pr,leg,vm,vl,row,minimal⟩ :=
    host.minimum ex tr Γ labE a₀.ord nd (S := Tree) (Rank := Tower) (Sats := a₀.sats) (Lang := e.lang)
      (by rw [ha,hp]; exact e.root)
  rw [hp] at row
  have st : M.mem (M.succ α) (M.succ θ) := by
    obtain ⟨_,_,_,_,_,_,rfl,_,sp,_⟩ := row
    exact (pair_domain a₀.satMap sp).1
  obtain ⟨g,gm,tu,truth⟩ := e.read_entry row
  have tree := (pair_domain gm tu.1).2
  have da := first_label tr abc dk delay live st tree a₀
  obtain ⟨ut,ar,_⟩ := gate.active ha ex tr pr
  have eligible := leg
  rw [ha] at eligible
  obtain ⟨_,mark,data⟩ := (e.selected_legal choices r ut).mp eligible
  have copied := e.repeat_at ad da st pr.2.1 ut ar gm truth data
  obtain ⟨β,lt,hit⟩ := gate.drop ha hp hr ex tr av wood
    seven live pr leg vm vl gm tu empty ad copied mark
  exact minimal _ lt hit


end NodeCode
end Policies
end Arena
end IU13B1.Neeman
