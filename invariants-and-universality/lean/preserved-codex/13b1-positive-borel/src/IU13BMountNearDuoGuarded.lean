import IU13BMountNearDuoAddresses
import IU13BMountNearDuoFamily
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


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}

abbrev Contract := (N : ZFCModel.{0}) → N.obj → N.obj → N.obj → N.obj → N.obj → Prop

def Coded (Q : Contract) := Scope.codesIn (fun N U r => Q N U (r 0) (r 1) (r 2) (r 3))

def Checks (M : ZFCModel.{0}) (U δ K d q g : M.obj) (Q : Contract) :=
  ∀ a, M.mem a U → (∀ i, M.mem i q → M.atPair a i (M.app g i)) → Q M U δ K d a

theorem guarded {Q : Contract} (law : Coded Q) (qw : M.mem q M.omega)
    (nm : FamilyAt a₀ Nxt)
    (stock : Pattern.Stock M a₀.PP a₀.rawStock k X a₀.F Nxt a₀.var a₀.glob)
    (col : ∀ U S, M.atPair X U S → M.isTrans U ∧ M.mem δ U ∧ M.sub (M.app W δ) U) :
    Pattern.Single M a₀.rawStock k X a₀.F Nxt
      (fun m U g => Checks M U δ (M.app m (M.app a₀.enc M.empty)) (M.app m (M.app a₀.enc M.one))
        q g Q) (fun j => M.mem j q) := by
  let z₀ := M.app a₀.enc M.empty
  let z₁ := M.app a₀.enc M.one
  obtain ⟨dd,kk,tt,seen⟩ := addresses nm
  have cols U S (us : M.atPair X U S) := (col _ _ us).1
  have large U S (us : M.atPair X U S) : M.sub M.omega U :=
    fun _ h => (col _ _ us).2.2 _
      (a₀.stages.ordinals a₀.inc.1.1 (at_top _ _) _ (a₀.inc.1.1.1 _ a₀.inc.2.1 _ h))
  let l : Nat → Pattern.Term M := fun
    | 0 => .label (fun _ => δ)
    | 1 => .label (fun m => M.app m z₀)
    | 2 => .label (fun m => M.app m z₁)
    | _ => .index M.empty
  have ok : ∀ i, (l i).good a₀.var Nxt a₀.glob (M.succ q) := by
    rintro (_|(_|(_|i)))
    · exact dd
    · exact kk
    · exact tt
    exact zero_successor qw
  have mem : ∀ U S, M.atPair X U S → ∀ m, M.mem m Nxt → ∀ g, M.Map g M.omega U →
      ∀ i, M.mem ((l i).val m g) U := by
    intro U S us m mn g gm
    rintro (_|(_|(_|i)))
    · exact (col _ _ us).2.1
    · exact (col _ _ us).2.2 _ (seen _ mn).1
    · exact (col _ _ us).2.2 _ (seen _ mn).2
    exact (gm.2 _ M.laws.infinity.1.1).1
  have test := Pattern.implies stock (Pattern.all_slots stock cols large qw)
    (Pattern.local_formula stock cols law (M.laws.infinity.1.2 _ qw) l ok mem)
  apply Pattern.quantify stock test
    (fun m U g a => (∀ i, M.mem i q → M.atPair a i (M.app g i)) → Q M U δ (M.app m z₀) (M.app m z₁) a)
  · intro U S us m mn g gm x xu f fm sh
    change ((∀ i, M.mem i q → M.atPair (M.app f M.empty) i (M.app f (M.succ i))) →
      Q M U δ (M.app m z₀) (M.app m z₁) (M.app f M.empty)) ↔ _
    rw [map_at fm sh.1]
    refine imp_congr (forall_congr' fun i => imp_congr_right fun iq => ?_) Iff.rfl
    rw [map_at fm (sh.2 _ (M.omega_ord.1 _ qw i iq))]
  exact fun _ _ h => pred_lt qw (h.elim id id)

end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
