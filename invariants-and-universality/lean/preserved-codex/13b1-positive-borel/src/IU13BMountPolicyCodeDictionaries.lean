import IU13BMountPolicyCodeSpectrum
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

variable (ps : Parser M δ W Prod Raw F EncName Pool Names Var namedδ Global Par Codes Free
    EL ER ML MR Mk Fl Fr Bdy Window)
include ps

theorem Parser.dictionaries :
    ∃ k N, Pattern.Stock M Prod Raw k Window F N Var Global ∧
      (∀ m, M.mem m N ↔ ∃ t, M.mem t (M.app W δ) ∧ m = names M (M.app EncName M.empty) t) := by
  obtain ⟨N,cut⟩ := M.cut Names (push (M.app W δ) (M.env (M.app EncName M.empty)))
    (fun s => ∃ t v, M.mem t (s 1) ∧ v = M.ordered (s 2) t ∧ s 0 = M.pair v v)
    (by sets16410)
  have test m : M.mem m N ↔ ∃ t, M.mem t (M.app W δ) ∧ m = names M (M.app EncName M.empty) t := by
    rw [cut]
    constructor
    · rintro ⟨_,t,_,b,rfl,eq⟩
      exact ⟨t,b,eq⟩
    rintro ⟨t,b,rfl⟩
    exact ⟨(dictionary ps.book ps.finite ps.gl (ps.pool _ b)).1,t,_,b,rfl,rfl⟩
  obtain ⟨k,id⟩ := identity_exists M
  refine ⟨k,N,⟨ps.sy,id,?_,?_⟩,test⟩
  · intro m mn
    obtain ⟨t,kd,rfl⟩ := (test m).mp mn
    obtain ⟨nm,_⟩ := dictionary ps.book ps.finite ps.gl (ps.pool _ kd)
    refine ⟨ps.sy,id,?_⟩
    intro U Sat us
    obtain ⟨tr,du,sub,frozen⟩ := ps.stage _ _ us
    refine frozen_compiler_rows ps.sy id ps.rawFree tr
      (tr _ (sub _ (parse_raw_rank ps.inc ps.lev ps.sy))) ps.prod nm ?_ ps.dec frozen
    intro j v e
    rcases e with h|h
    · rw [(name_read.mp h).2]
      exact sub _ kd
    rw [((ps.gl _ _).mp h).2]
    exact du
  intro i iw
  obtain ⟨t,tw,var,g⟩ := ps.book.variables _ iw
  refine ⟨t,tw,var,?_,fun _ h => g ((ps.gl _ _).mp h).1⟩
  intro m mn y my
  obtain ⟨b,_,rfl⟩ := (test m).mp mn
  have eq := (name_read.mp my).1
  apply ps.book.privateVar _ _ (ps.book.enc.2 _ M.laws.infinity.1.1).2 i
  rw [←eq]
  exact (var _).mpr rfl

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
