import IU13BMountPolicyCodeCutLaws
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

namespace Cut
open Rule5 Rule5.Scope

theorem finite_up (lev : levels M μ V) (o : M.Ordinal μ)
    (el : Elementary M (M.app V μ) P f) (tp : M.isTrans P) (h : M.mem x (M.app V μ)) :
    FiniteCuts M P :=
  (Witness.transport_local finite_cuts_code el (lev.trans o (at_top _ _)) tp
    0 (fun _ => x) h (fun _ _ => h)).mp (finite_cuts lev)

structure Stock (M : ZFCModel.{0}) (U S PS : M.obj) : Prop where
  cut : FiniteCuts M U
  tr : M.isTrans U
  su : M.mem S U
  pu : M.mem PS U
  power : ScopedPower M U S PS

namespace Stock
variable (o : Stock M U S PS)
include o

theorem sub (p : M.mem D PS) : M.sub D S :=
  (o.power _ (o.tr _ o.pu _ p)).mp p

theorem assign (s : M.sub D S) (v : M.mem L U)
    (a : ∀ x, M.mem x U → (M.mem x D ↔ M.mem x L)) : M.mem D PS := by
  have eq : D = L := M.laws.ext _ _ fun x =>
    ⟨fun h => (a x (o.tr _ o.su _ (s x h))).mp h,fun h => (a x (o.tr _ v _ h)).mpr h⟩
  exact (o.power _ (eq.symm ▸ v)).mpr s

theorem equal (iu : M.mem i U) (ju : M.mem j U) (s : M.mem D (M.power S))
    (a : Equality M U S D i j) : M.mem D PS := by
  obtain ⟨L,v,b⟩ := o.cut.1 _ o.su _ iu _ ju
  exact o.assign ((M.laws.power_spec _ _).mp s) v fun _ h => (a _ h).trans (b _ h).symm

theorem member (iu : M.mem i U) (ju : M.mem j U) (s : M.mem D (M.power S))
    (a : Scope.Membership M U S D i j) : M.mem D PS := by
  obtain ⟨L,v,b⟩ := o.cut.2.1 _ o.su _ iu _ ju
  exact o.assign ((M.laws.power_spec _ _).mp s) v fun _ h => (a _ h).trans (b _ h).symm

theorem neg (p : M.mem D PS) (a : minus M S D L) : M.mem L PS := by
  obtain ⟨L',v,b⟩ := o.cut.2.2.1 _ o.su _ (o.tr _ o.pu _ p)
  exact o.assign (fun _ h => ((a _).mp h).1) v fun _ h => (a _).trans (b _ h).symm

theorem conj (p : M.mem D PS) (q : M.mem E PS) (a : meet M D E L) : M.mem L PS := by
  obtain ⟨L',v,b⟩ := o.cut.2.2.2.1 _ (o.tr _ o.pu _ p) _ (o.tr _ o.pu _ q)
  exact o.assign (fun _ h => o.sub p _ ((a _).mp h).1) v fun _ h => (a _).trans (b _ h).symm

theorem proj (nu : M.mem n U) (iu : M.mem i U) (p : M.mem D PS) (s : M.mem L (M.power S))
    (a : Project M U n S D i L) : M.mem L PS := by
  obtain ⟨L',v,b⟩ := o.cut.2.2.2.2 _ nu _ o.su _ (o.tr _ o.pu _ p) _ iu
  exact o.assign ((M.laws.power_spec _ _).mp s) v fun _ h => (a _ h).trans (b _ h).symm

end Stock
end Cut
end NodeCode
end Policies
end Arena
end IU13B1.Neeman
