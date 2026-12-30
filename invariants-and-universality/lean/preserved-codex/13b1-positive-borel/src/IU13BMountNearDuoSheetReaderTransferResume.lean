import IU13BMountNearDuoSheetReaderImageResume
import IU13BMountNearDuoSheetReaderRetainRank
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
variable {N : M.obj}
theorem transfer_resume
    (old : StageLevel p₀ I₀ E₀ d u R Z X f)
    (next : StageLevel p₀ I₀ E₀ d u R Z N h)
    (step : Elementary M X N g)
    (comp : ∀ a, M.mem a Z → M.app h a = M.app g (M.app f a))
    (gx : M.mem Γ Z) (kw : M.mem k M.omega)
    (mark : M.atPair a₁.marks (M.ordered s t) m) (hx : M.mem H X) (ax : M.mem A X)
    (law : Law M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Tree) (M.app f Γ) (M.app f νL) k s t H A
      (M.app f e₁.atoms.types) m)
    (hit : M.mem v (M.app g A))
    (entry : Entered e₁ h i (M.succ k) v) (mb : M.mem m (M.app e₁.payload v)) :
    Branch.Continues M M.empty M.omega (M.app h Tower) (M.app h a₁.sats) (M.app h e₁.lang)
      (M.app h e₁.payload) (M.app h Tree) (M.app h Γ) (M.app h νL) k s t (M.app g H) v := by
  have q := old.cut
  have st := old.kit.stock
  have mapped (x) (xz : M.mem x Z) := (q.arrow.1.2 _ xz).1
  have fixed (x) (xd : M.mem x (M.app W d)) : M.mem x X ∧ M.app g x = x := by
    have mem := mapped _ (q.rank _ xd)
    have eq := comp _ (q.rank _ xd)
    rw [q.fixed _ xd] at mem
    rw [q.fixed _ xd,next.cut.fixed _ xd] at eq
    exact ⟨mem,eq.symm⟩
  obtain ⟨pair,md⟩ := old.kit.under _ _ mark
  obtain ⟨sd,td⟩ := ordered_parts (a₁.stages.trans a₁.inc.1.1 (below_top q.below)) pair
  have small := a₁.stages.ordinals a₁.inc.1.1 (below_top q.below)
  have om := fixed _ (small _ q.strong.2.1)
  have ez := fixed _ (small _ (q.strong.1.1.1 _ q.strong.2.1 _ M.laws.infinity.1.1))
  have fk := fixed _ (small _ (q.strong.1.1.1 _ q.strong.2.1 _ kw))
  have up := lift_law step q.target next.cut.target ez.1 om.1 (mapped _ st.rz) (mapped _ st.sz)
    (mapped _ st.lz) (mapped _ q.pay) (mapped _ st.tree) (mapped _ gx) (mapped _ st.low)
    fk.1 (fixed _ sd).1 (fixed _ td).1 hx ax (mapped _ q.types) (fixed _ md).1 law
  rw [ez.2,om.2,fk.2,(fixed _ sd).2,(fixed _ td).2,(fixed _ md).2,←comp _ st.rz,←comp _ st.sz,
    ←comp _ st.lz,←comp _ q.pay,←comp _ st.tree,←comp _ gx,←comp _ st.low,←comp _ q.types] at up
  exact up _ hit entry.1 _ entry.2.2.2 mb
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

