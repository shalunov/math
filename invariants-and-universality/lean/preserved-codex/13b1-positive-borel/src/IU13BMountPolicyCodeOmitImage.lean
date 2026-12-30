import IU13BMountPolicyCodeTautology
import IU13BMountDeriveUpDigits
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

variable {Worlds νH τ ξ ψ : M.obj}

open Rule5.Scope
variable {PS PR B' D' : M.obj}

variable {C₀ Low Small t₃ t₄ t₅ t₆ t₇ : M.obj}

open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll

def OmitDomain (M : ZFCModel.{0}) (d x : M.obj) :=
  ∀ c m, M.atPair x c m → ∀ l i, M.atPair m l i → ¬ M.mem d i

def OmitIn (M : ZFCModel.{0}) (X d x : M.obj) :=
  ∀ c, M.mem c X → ∀ m, M.mem m X → graphIn M X x c m →
    ∀ l, M.mem l X → ∀ i, M.mem i X → graphIn M X m l i → ¬ M.mem d i

theorem omit_iff (tr : M.isTrans X) (xm : M.mem x X) :
    OmitIn M X d x ↔ OmitDomain M d x := by
  constructor
  · intro h c m cm l i li
    obtain ⟨cx,mx⟩ := Current.fields tr (tr _ xm _ cm)
    obtain ⟨lx,ix⟩ := Current.fields tr (tr _ mx _ li)
    exact h _ cx _ mx ((graphIn_iff tr xm cx mx).mpr cm) _ lx _ ix ((graphIn_iff tr mx lx ix).mpr li)
  · intro h c cx m mx cm l lx i ix li
    exact h _ _ ((graphIn_iff tr xm cx mx).mp cm) _ _ ((graphIn_iff tr mx lx ix).mp li)

theorem omit_image (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (dx : M.mem d X) (xx : M.mem x X) (old : OmitDomain M d x) :
    OmitDomain M (M.app j d) (M.app j x) := by
  have test : Adm M (fun N s => OmitIn M N (s 4) (s 5)) :=
    (((graphIn_adm_wide M 12 5 0 1 (by decide) (by decide) (by decide)).imp
      ((((graphIn_adm_wide M 12 1 2 3 (by decide) (by decide) (by decide)).imp
        (Emb.member M 4 3).neg).all 3).all 2)).all 1).all 0
  have eq : OmitIn M X d x ↔ OmitIn M Y (M.app j d) (M.app j x) :=
    elementary_transfer_parameters el test 5 (fun _ => d) xx (fun _ _ => dx)
  exact (omit_iff ty (el.1.2 _ xx).1).mp (eq.mp ((omit_iff tx xx).mpr old))

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
