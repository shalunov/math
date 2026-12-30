import IU13BMountSlotPaired
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


variable {J₀ J₁ I₀ I₁ Q₀ F₀ A₀ f₀ S₀ B₀ g₀ A₁ f₁ S₁ B₁ g₁ : M.obj}


open IU13B1.NativeGstar.Rule5Mount
variable {B₀₀ : Rule5Mount.Book M} {I Z₀ O append raw₀ typed : M.obj}
variable {E' : M.obj}

variable (gate : Gate e νH E) (st : Stock e E E')
include gate st

open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
variable {κ t' : M.obj}
variable {𝓔 : ZFCModel.{0}} {ι : Inclusion M 𝓔}
variable {host : Ground M δ W Clock}
variable {enumE indexE leadE histE playE moveE labE : 𝓔.obj}
variable (ha : host.atoms = OfferedAt e A E') (hp : host.payload = e.payload) (hr : host.marks = a₀.marks)
    (ex : Expansion ι host enumE moveE indexE leadE) (tr : Track ι host moveE histE playE)
    (av : Policies.Available ι δ W enumE)
include ha hp hr ex tr av

omit hp hr av gate in
theorem previous_placed (pr : Previous ι host histE moveE j k t u w) :
    M.mem u e.atoms.types ∧ M.atPair e.atoms.arity u (M.succ (M.succ k)) ∧ Placed e u := by
  obtain ⟨l,hit⟩ := pr.2.2.2.1
  obtain ⟨h,y,_,_,_,he,_,move,ye,_⟩ := host.round ex tr pr.1
  rw [he] at ye
  rw [ι.inj _ _ (ye.trans hit.symm)] at move
  obtain ⟨hh,ym,_⟩ := host.scheme.key move
  obtain ⟨r,_,_,eq,_,_,rm,ut,ar,el,_⟩ := (host.scheme.mount.rows _ hh _ ym).mp move
  obtain ⟨lt,eu⟩ := ordered_inj (M:=M) (ordered_inj (M:=M) eq).2
  have len := pr.2.2.1
  rw [lt] at len
  have eqk : k = r.k := M.laws.ext _ _ fun i =>
    ⟨fun m => (pair_domain rm (len.2 _ m).2).1,
      fun m => (pair_domain len (rm.2 _ m).2).1⟩
  rw [eqk,eu]
  rw [ha] at ut ar el
  exact ⟨ut,ar,((st _).mp el).2.2⟩

omit hp hr av gate in
theorem previous_position (pr : Previous ι host histE moveE j k t u w)
    (at₀ : M.mem η (M.succ θ)) (dh : M.mem δ η)
    (gm : M.Map g M.omega (M.app Tower η))
    (hit : Loom.typeTruth M (M.app e.lang u) (M.app a₀.sats η) g (M.app e.payload u)) :
    Indexed M k g ∧ η = M.succ (M.app g (M.succ k)) := by
  obtain ⟨ut,ar,placed⟩ := previous_placed st ha ex tr pr
  have h := placed.reread ut ar pr.2.1 at₀ dh gm hit
  exact ⟨h.1,actual_height a₀.ord a₀.lev at₀ h.2⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
