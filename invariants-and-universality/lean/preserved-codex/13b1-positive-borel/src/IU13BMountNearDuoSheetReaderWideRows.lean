import IU13BMountNearDuoSheetReaderSittingFixed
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

def WideRows (N : ZFCModel.{0}) (U δ W : N.obj) :=
  ∀ i, N.mem i δ → ∀ B, N.mem B U → WideRank N U i B →
    Val N W i B ∧ N.isTrans B ∧
    ∀ a, N.mem a i → ∀ C, N.mem C U → N.atPair W a C → N.mem C B

theorem widerows_code (δ W : Nat) :
    Scope.codesIn (fun N U r => WideRows N U (r δ) (r W)) := by
  exact Scope.changeCode (Scope.ciBall δ (Scope.ciAll (Scope.ciImp (wide_code 1 0)
    (Scope.ciAnd (val_code (W+2) 1 0)
    (Scope.ciAnd (trans_code 0)
    (Scope.ciBall 1 (Scope.ciAll (Scope.ciImp (Scope.ciEntry (W+4) 1 0)
    (Scope.ciMem 0 2))))))))) (fun _ _ _ => Iff.rfl)
theorem lift_widerows {δ W : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem δ X) (h1 : M.mem W X)
    (law : WideRows M X δ W) :
    WideRows M P (M.app f δ) (M.app f W) := by
  let row : Nat → M.obj := push δ (fun _ => W)
  have valid : ∀ i, M.mem (row i) X := push_read h0 (fun _ => h1)
  exact (transport_local (widerows_code 0 1) el tx tp 1 row h1 (fun i _ => valid i)).mp law

theorem wide_rows (inc : Inaccessible M δ) (lev : levels M δ W)
    (o : M.Ordinal μ) (v : levels M μ V) (dm : M.mem δ μ) :
    WideRows M (M.app V μ) δ W := by
  intro i id B _ row
  have eq := ((wide_iff o v (at_top _ _)).mp row).2.trans
    (v.agree lev o (below_top dm) (below_top id))
  subst B
  refine ⟨val_at lev.1.choose_spec (below_top id),lev.trans inc.1.1 (below_top id),?_⟩
  intro a ai C _ ac
  rw [←map_at lev.1.choose_spec ac]
  exact (lev.2 _ (below_top id) _).mpr ⟨a,ai,fun _ h => h⟩

theorem image_wide_rows (now : StageLevel p₀ I₀ E₀ d u R (M.app V μ) X f)
    (o : M.Ordinal μ) (v : levels M μ V) (dm : M.mem δ μ) :
    WideRows M X δ (M.app f W) := by
  have m := now.cut
  have up := lift_widerows m.arrow m.source m.target now.kit.stock.dx now.kit.stages
    (wide_rows a₁.inc a₁.stages o v dm)
  rwa [now.fix] at up

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
