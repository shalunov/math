import IU13BMountPolicyCodeNames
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

structure Parser (M : ZFCModel.{0}) (δ W Prod Raw F EncName Pool Names Var namedδ Global Par Codes Free
    EL ER ML MR Mk Fl Fr Bdy Window : M.obj) : Prop where
  inc : Inaccessible M δ
  lev : levels M δ W
  sy : Rule5.Frame.Syntax M Prod Raw
  rawFree : RawFree M Raw Var F
  finite : FiniteNames M EncName Pool Names
  pool : M.sub (M.app W δ) Pool
  book : AddressBook M EncName Var namedδ
  gl : ∀ j x, M.atPair Global j x ↔ j = namedδ ∧ x = δ
  prod : M.Product Raw Names Codes
  lift : ∀ c m, M.mem c Raw → M.mem m Names → ∀ i,
    M.atPair Free (M.ordered c m) i ↔ M.mem i M.omega ∧ M.atPair F c i
  dec : RawDecoders M Raw EL ER ML MR Mk Fl Fr Bdy
  nonempty : ∃ U Sat, M.atPair Window U Sat
  stage : ∀ U Sat, M.atPair Window U Sat → M.isTrans U ∧ M.mem δ U ∧ M.sub (M.app W δ) U ∧
    FrozenGlobal M U Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy Sat

variable (a₀ : Parser M δ W Prod Raw F EncName Pool Names Var namedδ Global Par Codes Free
    EL ER ML MR Mk Fl Fr Bdy Window)
include a₀

theorem Parser.emit (qw : M.mem q M.omega) (kd : M.mem (M.ordered s t) (M.app W δ)) :
    ∃ mark, M.mem mark Codes ∧ Rule5FreeInPrefix M Free mark (M.succ q) ∧
      (∃ c, M.mem c Raw ∧ mark = code M c (M.app EncName M.empty) (M.ordered s t)) ∧
      ∀ U Sat, M.atPair Window U Sat → ∀ g, M.Map g M.omega U →
        (M.atPair Sat mark g ↔ Current.NodeAt M q s t g) := by
  obtain ⟨idx,id⟩ := identity_exists M
  obtain ⟨nm,vars,ct⟩ := dictionary a₀.book a₀.finite a₀.gl (a₀.pool _ kd)
  let dict := names M (M.app EncName M.empty) (M.ordered s t)
  have rows : Rule5.Frame.Uniform.Family M Prod Raw idx Window F dict Var Global := by
    refine ⟨a₀.sy,id,?_⟩
    intro U Sat us
    obtain ⟨tr,du,sub,frozen⟩ := a₀.stage _ _ us
    refine frozen_compiler_rows a₀.sy id a₀.rawFree tr
      (tr _ (sub _ (parse_raw_rank a₀.inc a₀.lev a₀.sy))) a₀.prod nm ?_ a₀.dec frozen
    intro j v e
    rcases e with h|h
    · rw [(name_read.mp h).2]
      exact sub _ kd
    rw [((a₀.gl _ _).mp h).2]
    exact du
  obtain ⟨p,valid⟩ := compile_node rows vars (fun _ _ h => (a₀.stage _ _ h).1) ct
    (fun _ _ h => (a₀.stage _ _ h).2.2.1 _ kd) qw
  obtain ⟨U,Sat,us⟩ := a₀.nonempty
  obtain ⟨c,cr,e,dep⟩ := (valid _ _ us).1
  refine ⟨p,(a₀.prod _).mpr ⟨_,_,cr,nm,e⟩,?_,⟨c,cr,e⟩,fun _ _ h => (valid _ _ h).2⟩
  intro i pi
  change M.atPair Free p i at pi
  rw [e] at pi
  exact (a₀.lift _ _ cr nm i).mp pi |>.elim (dep i)

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
