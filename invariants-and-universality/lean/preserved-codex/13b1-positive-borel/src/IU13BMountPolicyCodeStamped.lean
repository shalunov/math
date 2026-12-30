import IU13BMountPolicyCodeReadTests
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

variable {η bank : M.obj}

def RuleSeven (e : Equipped a₀ Tree Subtype High Cap) :=
  ∃ Window bank, Schedule M δ a₀.rawStock a₀.free Window a₀.codes bank ∧
    (∀ U S, M.atPair Window U S ↔ ∃ η, M.mem η (M.succ θ) ∧ M.mem δ η ∧
      M.atPair a₀.sats η S ∧ U = M.app Tower η) ∧
    Switches M e.atoms.types e.payload e.atoms.high e.atoms.cap bank

def Equipped.bind (σ h c : M.obj) : Equipped a₀ Tree σ h c :=
  ⟨{e.atoms with subtype := σ, high := h, cap := c},e.payload,e.lang,e.cells,e.pairs,e.realTable,
    e.dcp,e.cellProd,e.pairProd,e.real,e.ext,e.root,e.ar,e.pm,e.auth,e.tokens,e.lm,e.langs,e.dm,e.bx,
    rfl,rfl,rfl,e.sub,e.arity⟩

theorem Equipped.bind_seven (σ : M.obj) : ∃ h c, RuleSeven (e.bind σ h c) := by
  obtain ⟨window,valid,ps⟩ := a₀.wide
  obtain ⟨bank,sc⟩ := ps.schedule
  obtain ⟨h,c,sw⟩ := switches M _ _ _ _ _ _ _ _ sc e.pm
  exact ⟨h,c,window,bank,sc,valid,sw⟩

theorem Equipped.seven (seven : RuleSeven e)
    (wt : M.mem w e.atoms.types) (ar : M.atPair e.atoms.arity w (M.succ q))
    (qw : M.mem q M.omega) (ht : M.mem η (M.succ θ)) (dh : M.mem δ η)
    (fm : M.Map f M.omega (M.app Tower η))
    (old : typeTruth M (M.app e.lang w) (M.app a₀.sats η) f (M.app e.payload w)) :
    (M.atPair e.atoms.high w q ↔ Tall M (M.app Tower η) δ (M.app f M.empty) (M.app f q)) ∧
    (M.atPair e.atoms.cap w q ↔ Latest M (M.app Tower η) (M.app f q)) := by
  obtain ⟨window,bank,sc,valid,sw⟩ := seven
  obtain ⟨p,c,key,_,pc,cc,pp,cp,read⟩ := sc _ qw
  obtain ⟨a,b⟩ := sw _ _ wt qw _ _ key
  obtain ⟨t,l⟩ := read _ _ ((valid _ _).mpr ⟨_,ht,dh,(a₀.satMap.2 _ ht).2,rfl⟩) _ fm
  exact ⟨a.trans ((old _).trans ((and_iff_right (e.plain wt ar pc pp)).trans t)),
    b.trans ((old _).trans ((and_iff_right (e.plain wt ar cc cp)).trans l))⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
