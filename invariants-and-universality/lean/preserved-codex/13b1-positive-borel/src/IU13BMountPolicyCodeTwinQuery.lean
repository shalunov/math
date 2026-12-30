import IU13BMountPolicyCodeTwinAddr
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

variable {Worlds νH τ ξ ψ : M.obj}

open Rule5.Scope
variable {PS PR B' D' : M.obj}

variable {C₀ Low Small t₃ t₄ t₅ t₆ t₇ : M.obj}

open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll

variable {Signed Lq v : M.obj}

variable {i₀ α₀ K₀ R' Y' j₀ E' F' H' l₀ r' : M.obj}

variable {ρ i' a'₀ r₀ f₀ t₀ T' G' Y₀ U' j' : M.obj}

variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) Par}
variable {e₁ : Equipped a₁ Tree Subtype High Cap}
variable (reg : Regional M δ W (M.app Tower θ) P d ρ f)

variable {μ f' z₀ P' : M.obj}

variable {r₁ : GStarRound M}
abbrev TwinQuery := (V : ZFCModel.{0}) → V.obj → V.obj → V.obj → V.obj → V.obj → V.obj → Prop

def TwinCoded (Q : TwinQuery) :=
  Rule5.Scope.codesIn (fun V U r => Q V U (r 0) (r 1) (r 2) (r 3) (r 4))

def LastFront (M : ZFCModel.{0}) (U δ t K q g : M.obj) (Q : TwinQuery) :=
  ∃ a, M.mem a U ∧ (∀ i, M.mem i q → M.atPair a i (M.app g i)) ∧ Q M U δ t K a (M.app g q)

variable (ps : Parser M δ W Prod Raw F EncName Pool Names Var namedδ Global Par Codes Free
    EL ER ML MR Mk Fl Fr Bdy Window)
variable (nd : ∀ m, M.mem m N ↔ ∃ t, M.mem t (M.app W δ) ∧ m = TwinKey.dict M EncName K t)
include ps nd

theorem Parser.twin_query {Q : TwinQuery} (law : TwinCoded Q)
    (s : Pattern.Stock M Prod Raw Idx Window F N Var Global)
    (kd : M.mem K (M.app W δ)) (qw : M.mem q M.omega) :
    Pattern.Single M Raw Idx Window F N
      (fun m U g => LastFront M U δ (M.app m (M.app EncName M.empty)) K q g Q)
      (fun j => M.mem j (M.succ q)) := by
  let z := M.app EncName M.empty
  obtain ⟨dd,kk,ak,seen⟩ := ps.twin_addr nd kd
  have cols U S (us : M.atPair Window U S) := (ps.stage _ _ us).1
  have large U S (us : M.atPair Window U S) : M.sub M.omega U :=
    fun _ h => (ps.stage _ _ us).2.2.1 _
      (ps.lev.ordinals ps.inc.1.1 (at_top _ _) _ (ps.inc.1.1.1 _ ps.inc.2.1 _ h))
  have sw := M.laws.infinity.1.2 _ qw
  let l : Nat → Pattern.Term M := fun
    | 0 => .label (fun _ => δ)
    | 1 => .label (fun m => M.app m z)
    | 2 => .label (fun _ => K)
    | 3 => .index M.empty
    | _ => .index (M.succ q)
  have ok : ∀ i, (l i).good Var N Global (M.succ (M.succ q)) := by
    rintro (_|(_|(_|(_|i))))
    · exact dd
    · exact kk
    · exact ak
    · exact zero_successor sw
    exact at_top _ _
  have mem : ∀ U S, M.atPair Window U S → ∀ m, M.mem m N → ∀ g, M.Map g M.omega U →
      ∀ i, M.mem ((l i).val m g) U := by
    intro U S us m mn g gm
    rintro (_|(_|(_|(_|i))))
    · exact (ps.stage _ _ us).2.1
    · exact (ps.stage _ _ us).2.2.1 _ (seen _ mn)
    · exact (ps.stage _ _ us).2.2.1 _ kd
    · exact (gm.2 _ M.laws.infinity.1.1).1
    exact (gm.2 _ sw).1
  have both := Pattern.conjoin s (Pattern.all_slots s cols large qw)
    (Pattern.local_formula s cols law (M.laws.infinity.1.2 _ sw) l ok mem)
  apply Pattern.exists_one s both
    (fun m U g a => (∀ i, M.mem i q → M.atPair a i (M.app g i)) ∧ Q M U δ (M.app m z) K a (M.app g q))
  · intro U S us m mn g gm x xu f fm sh
    change ((∀ i, M.mem i q → M.atPair (M.app f M.empty) i (M.app f (M.succ i))) ∧
      Q M U δ (M.app m z) K (M.app f M.empty) (M.app f (M.succ q))) ↔ _
    rw [map_at fm sh.1,map_at fm (sh.2 _ qw)]
    refine and_congr (forall_congr' fun i => imp_congr_right fun iq => ?_) Iff.rfl
    rw [map_at fm (sh.2 _ (M.omega_ord.1 _ qw i iq))]
  exact fun _ _ h => pred_lt sw (h.elim (fun x => below_top x) id)
end NodeCode
end Policies
end Arena
end IU13B1.Neeman
