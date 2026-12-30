import IU13BMountPolicyCodeColumn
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

theorem column_adm (M : ZFCModel.{0}) :
    Adm M (fun X v => ColumnIn M X (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)) := by
  have k := Calculus.ordered_wide M 1 8 0 (by decide) (by decide) (by decide)
  have d := Calculus.ordered_wide M 2 7 1 (by decide) (by decide) (by decide)
  have name : Adm M (fun Z v => IsPair M Z (v 2) (v 2) (v 3)) :=
    ((Emb.member M 11 3).iff ((Emb.equal M 11 2).or (Emb.equal M 11 2))).all 11
  have p := Calculus.ordered_wide M 4 6 3 (by decide) (by decide) (by decide)
  have key := (k.and (d.and (name.and (p.and (Emb.member M 4 9))))).some 4 |>.some 3 |>.some 2 |>.some 1
  refine (((Emb.member M 0 10).iff ((Emb.member M 0 5).and key)).all 0).congr ?_
  intro Z v
  simp (disch := decide) only [ColumnIn, Function.update_self, Function.update_of_ne]

theorem Column.image (col : Column M T c z K y R) (el : Elementary M X P f)
    (tx : M.isTrans X) (tp : M.isTrans P) (tm : M.mem T X) (cm : M.mem c X)
    (zm : M.mem z X) (km : M.mem K X) (ym : M.mem y X) (rm : M.mem R X) :
    Column M (M.app f T) (M.app f c) (M.app f z) (M.app f K) (M.app f y) (M.app f R) := by
  let row := fun i : Nat => if i = 5 then T else if i = 6 then c else if i = 7 then z
    else if i = 8 then K else y
  have h i (_ : i < 10) : M.mem (row i) X := by
    unfold row
    split
    · exact tm
    split
    · exact cm
    split
    · exact zm
    split <;> assumption
  have eq : ColumnIn M X T c z K y R ↔ ColumnIn M P (M.app f T) (M.app f c) (M.app f z)
      (M.app f K) (M.app f y) (M.app f R) :=
    elementary_transfer_parameters el (column_adm M) 10 row rm h
  exact (columnIn_iff tp (el.1.2 _ tm).1 (el.1.2 _ cm).1 (el.1.2 _ zm).1 (el.1.2 _ km).1
    (el.1.2 _ ym).1 (el.1.2 _ rm).1).mp (eq.mp ((columnIn_iff tx tm cm zm km ym rm).mpr col))

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
