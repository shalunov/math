import IU13BMountPolicyCodeOdd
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

/- The exact witness data of Def. 3.6 / Note 3.7 in a realization at α+1.
Only dcp's retained coordinates are equated. -/
omit ha hp hr ex tr av in
def Projected (e : Equipped a₀ Tree Subtype High Cap) (k w α g : M.obj) :=
  ∃ η args σ f,
    M.mem η (M.succ α) ∧ M.mem δ η ∧ M.Map args (M.succ (M.succ k)) (M.app Tower η) ∧
    M.Map f M.omega (M.app Tower η) ∧ Perm M (M.succ (M.succ k)) σ ∧
    (∀ i, M.mem i (M.succ k) → M.app args i = M.app g i) ∧
    (∀ i, M.mem i (M.succ (M.succ k)) → M.app f i = M.app args (M.app σ i)) ∧
    typeTruth M (M.app e.lang w) (M.app a₀.sats η) f (M.app e.payload w)

theorem Equipped.projected_descent {r : GStarRound M}
    (wood : Woodin M δ) (seven : RuleSeven e) (live : Current.Every 𝓔 (ι.j Γ) (ι.j Tree) playE labE)
    (pr : Previous ι host histE moveE j r.k r.t r.u r.w) (leg : GStarI host.atoms r)
    (vm : M.Map X r.k Γ) (vl : 𝓔.sub (ι.j X) labE)
    (gm : M.Map g M.omega U) (tu : NativeRule6Tuple M Tree X r.k α g)
    (tree : M.mem (Policies.blank M) Tree) (ad : M.mem α θ)
    (old : Projected e r.k r.w α g) (marked : e.atoms.node r.w M.empty M.empty) :
    ∃ β, M.mem β α ∧ Appears ι host Tower a₀.sats e.lang Tree Γ β histE labE := by
  rw [ha] at leg
  obtain ⟨wt,wa,_,hi,cap⟩ := leg
  obtain ⟨η,args,σ,f,smaller,dh,_,fm,p,front,order,truth⟩ := old
  have ht : M.mem η (M.succ θ) := by
    rcases (M.mem_succ _ _).mp smaller with h|h
    · exact below_top (a₀.ord.1 _ ad _ h)
    exact h.symm ▸ below_top ad
  obtain ⟨a,b⟩ := e.seven seven wt wa (M.laws.infinity.1.2 _ pr.2.1) ht dh fm truth
  obtain ⟨last,db,bound⟩ := a.mp hi
  have bw := M.laws.infinity.1.2 _ pr.2.1
  have be := Rule5.ordinal_in_actual_rank a₀.ord a₀.lev ht last (fm.2 _ bw).1
  have low := bound.sound a₀.ord a₀.lev (below_top (below_le a₀.ord ht be))
  exact e.marked_descent ha hp hr ex tr av wood live pr wt wa vm vl gm tu tree ad
    smaller fm p front order last db (b.mp cap).2 low truth marked

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
