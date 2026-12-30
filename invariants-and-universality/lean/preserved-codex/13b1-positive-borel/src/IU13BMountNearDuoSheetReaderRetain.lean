import IU13BMountNearDuoSheetReaderAlongCodes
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
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
theorem Along.retain (path : Along e₁ τ w R Z P f L)
    (dt : M.mem i δ) (qw : M.mem q M.omega) (ut : M.mem u e₁.atoms.types)
    (ul : M.mem u L) (eq : u = Rule5.token M i q (M.app e₁.payload u)) :
    Entered e₁ f i q u := by
  have m₀ := path.step
  have z := m₀.source
  obtain ⟨nx,ne⟩ := m₀.nat (M.laws.infinity.1.2 _ qw)
  have gt := register_tokens (e₁ := e₁) z m₀.dom m₀.arity m₀.pay qw nx
  have pushed := enters_up m₀.arrow nx m₀.types m₀.dom m₀.arity m₀.pay path.rank path.codes path.dx gt
  have vd : M.mem (M.app W τ) (M.app W δ) :=
    (a₁.stages.2 _ (at_top _ _) _).mpr ⟨τ,m₀.below,fun _ a => a⟩
  rw [ne] at pushed
  have upper := (m₀.arrow.sub_iff z m₀.target (z _ path.rank _ vd) path.rank).mpr
    (a₁.stages.mono a₁.inc.1.1 (at_top _ _) m₀.below)
  have tp := m₀.target
  have ts := m₀.arrow.ordinal_sub_image z tp path.dx a₁.inc.1.1 _ dt
  have wp := path.covered _ ul
  have token : M.mem (M.ordered i (M.ordered (M.succ q) (M.app e₁.payload u))) L :=
    (congrArg (fun x => M.mem x L) eq).mp ul
  obtain ⟨il,ir⟩ := ordered_parts path.cut token
  have ip := path.covered _ ir
  have ix := path.covered _ il
  obtain ⟨nr,br⟩ := ordered_parts path.cut ir
  have bp := path.covered _ br
  have low := (M.laws.power_spec _ _).mp (e₁.pm.2 _ ut).1
  obtain ⟨m,h,k,l⟩ := pushed _ ix _ bp _ wp _ ip ts
    (fun _ _ b => path.keep_codes (low _ b) (path.cut _ br _ b)) (upper _ (path.large _ ul))
    ((ordered_in_iff tp ip (path.covered _ nr) bp).mpr rfl)
    ((ordered_in_iff tp wp ix ip).mpr eq)
  exact ⟨m,(graphIn_iff tp (m₀.arrow.1.2 _ m₀.dom).1 wp ix).mp h,
    (graphIn_iff tp (m₀.arrow.1.2 _ m₀.arity).1 wp (path.covered _ nr)).mp k,
    (graphIn_iff tp (m₀.arrow.1.2 _ m₀.pay).1 wp bp).mp l⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
