import IU13BMountPolicyCodeStrictBelow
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

variable {p₀ : Policy e Clock νH} {r₀ : GStarRound M}

variable {hist : M.obj}

def Moved (e : Equipped a₀ Tree Subtype High Cap)
    (νH k d x τ w g z : M.obj) :=
  ∃ i α E l p P T c j a C₀ y C B J,
    M.mem z i ∧ M.mem τ i ∧ Inaccessible M i ∧
    M.mem w (M.app W i) ∧ M.mem (M.app e.payload w) (M.app W i) ∧
    Extracted a₀ νH g (M.succ k) d i α E l p ∧
    M.mem τ (M.app j d) ∧ C₀ = M.app e.lang x ∧
    Transport a₀ νH g (M.succ k) d i α E P T c j a C₀ y C B (M.app e.payload x) J ∧
    RealizedBelow e k w νH a

theorem OddComparison.moved (cmp : OddComparison e νH k X s t u d x τ w g h)
    (wood : Woodin M δ) (gap : M.mem (M.succ (triple M νL)) νH)
    (bt : M.mem (M.succ νH) (M.succ θ)) (dh : M.mem δ νH)
    (kw : M.mem k M.omega) (vm : M.Map X k Γ)
    (moves : MovesAt a₀ νH d (M.succ k) g) (zd : M.mem z δ) :
    Moved e νH k d x τ w g z := by
  obtain ⟨i,α,E,l,p,zi,ti,ina,wi,pi,it⟩ := cmp.above_reply wood bt dh moves zd
  have qw := M.laws.infinity.1.2 _ kw
  obtain ⟨P,T,c,j,a,C₀,y,C,B,lower⟩ := it.lower_image bt dh qw cmp.upperMap
  have eq := lower.oldLanguage.unique (show LanguageRow a₀ (M.succ k) d (M.app e.lang x)
    from e.langs x d _ cmp.shortMem cmp.shortDom cmp.shortArity)
  have sat : typeTruth M C₀ (M.app a₀.sats (M.succ νH)) g (M.app e.payload x) := by
    rw [eq]; exact cmp.shortTruth
  obtain ⟨J,transport⟩ := lower.transport bt dh it.inside it.inaccessible it.above qw cmp.upperMap sat
  exact ⟨i,α,E,l,p,P,T,c,j,a,C₀,y,C,B,J,zi,ti,ina,wi,pi,it,transport.bound _ ti,eq,transport,
    cmp.below gap bt kw vm lower.padded⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
