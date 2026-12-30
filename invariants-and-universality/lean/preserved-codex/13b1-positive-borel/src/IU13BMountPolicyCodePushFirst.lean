import IU13BMountDeriveOrdered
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

open RankSets
variable {Y₁ Z₁ I₁ K₁ Z₂ V₁ E₁ E₂ G₁ W₁ q₁ T₁ f₁ : M.obj}
variable {D₀ : ZFCModel.{0}}

def FirstValue (M : ZFCModel.{0}) (X D z g h : M.obj) :=
  ∀ s, M.mem s X → ∀ a, M.mem a X → ∀ b, M.mem b X →
    M.mem s D → graphIn M X s z a → graphIn M X g a b → graphIn M X h s b

theorem push_first (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (dx : M.mem D X) (zx : M.mem z X) (gx : M.mem g X) (hx : M.mem h X)
    (read : ∀ s a b, M.mem s D → M.atPair s z a → M.atPair g a b → M.atPair h s b)
    (sd : M.mem s (M.app j D)) (sa : M.atPair s (M.app j z) a)
    (ab : M.atPair (M.app j g) a t₃) :
    M.atPair (M.app j h) s t₃ := by
  have test : Adm M (fun Z v => FirstValue M Z (v 3) (v 4) (v 5) (v 6)) :=
    (((Emb.member M 0 3).imp ((graphIn_adm_wide M 9 0 4 1 (by decide) (by decide) (by decide)).imp
      ((graphIn_adm_wide M 9 5 1 2 (by decide) (by decide) (by decide)).imp
      (graphIn_adm_wide M 9 6 0 2 (by decide) (by decide) (by decide))))).all 2 |>.all 1 |>.all 0)
  let v := fun n : Nat => if n = 3 then D else if n = 4 then z else g
  have ok n (_ : n < 6) : M.mem (v n) X := by unfold v; split <;> first | assumption | split <;> assumption
  have t : FirstValue M X D z g h ↔ FirstValue M Y (M.app j D) (M.app j z) (M.app j g) (M.app j h) :=
    elementary_transfer_parameters el test 6 v hx ok
  have w := t.mp (fun r rx x xx y yx rd p q =>
    (graphIn_iff tx hx rx yx).mpr (read r x y rd ((graphIn_iff tx rx zx xx).mp p)
      ((graphIn_iff tx gx xx yx).mp q)))
  have sy := ty _ (el.1.2 _ dx).1 _ sd
  have ay := edge_mem ty sy sa
  have by' := edge_mem ty (el.1.2 _ gx).1 ab
  exact (graphIn_iff ty (el.1.2 _ hx).1 sy by').mp
    (w s sy a ay t₃ by' sd ((graphIn_iff ty sy (el.1.2 _ zx).1 ay).mpr sa)
      ((graphIn_iff ty (el.1.2 _ gx).1 ay by').mpr ab))

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
