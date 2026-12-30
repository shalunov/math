import IU13BMountPolicyCodeDescend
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

theorem Equipped.marked_descent
    (wood : Woodin M δ) (live : Current.Every 𝓔 (ι.j Γ) (ι.j Tree) playE labE)
    (pr : Previous ι host histE moveE j k t u w)
    (wt : M.mem w e.atoms.types) (wa : M.atPair e.atoms.arity w (M.succ (M.succ k)))
    (vm : M.Map X k Γ) (vl : 𝓔.sub (ι.j X) labE)
    (gm : M.Map g M.omega U) (tu : NativeRule6Tuple M Tree X k α g)

    (tree : M.mem (Policies.blank M) Tree) (ad : M.mem α θ)
    (smaller : M.mem η (M.succ α)) (fm : M.Map f M.omega (M.app Tower η))
    (p : Perm M (M.succ (M.succ k)) σ)
    (front : ∀ i, M.mem i (M.succ k) → M.app args i = M.app g i)
    (order : ∀ i, M.mem i (M.succ (M.succ k)) → M.app f i = M.app args (M.app σ i))
    (last : M.Ordinal (M.app f (M.succ k))) (db : M.mem δ (M.app f (M.succ k)))
    (cap : MaxOrdinal M (M.app Tower η) (M.succ (M.succ (M.app f (M.succ k)))))
    (high : M.mem (M.app f M.empty) (M.app Tower (M.app f (M.succ k))))
    (old : typeTruth M (M.app e.lang w) (M.app a₀.sats η) f (M.app e.payload w))
    (marked : e.atoms.node w M.empty M.empty) :
    ∃ β, M.mem β α ∧ Appears ι host Tower a₀.sats e.lang Tree Γ β histE labE := by
  obtain ⟨lt,eq,_,top,back⟩ := read_height tree pr.2.1 vm gm tu a₀.ord a₀.lev ad smaller fm p front order last cap
  have ht : M.mem η (M.succ θ) := by
    rcases (M.mem_succ _ _).mp smaller with h|h
    · exact below_top (a₀.ord.1 _ ad _ h)
    exact h.symm ▸ below_top ad
  subst η
  have node := (e.current M.laws.infinity.1.1 (Calculus.empty_map M M.two)
    (Calculus.empty_map M M.omega) ht (below_top (below_top db)) fm old).mp marked
  obtain ⟨_,eq⟩ := force_tree pr.2.1 vm gm tu fm p front order top node.2
  rw [eq] at high
  exact ⟨_,lt,e.descend ha hp hr ex tr av wood live pr wt wa vm vl gm tu ht db high
    fm p front order back old⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
