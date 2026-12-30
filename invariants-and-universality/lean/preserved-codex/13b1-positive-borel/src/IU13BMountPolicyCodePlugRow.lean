import IU13BMountPolicyCodeColumnImage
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

def PlainRaw (a₀ : Materials M δ W θ Tower νL Pool Par) (q c : M.obj) :=
  M.mem c a₀.rawStock ∧ ∀ i, M.mem i M.omega → M.atPair a₀.F c i → M.mem i q

def fitted (a₀ : Materials M δ W θ Tower νL Pool Par) (c K w : M.obj) :=
  Plug M c (M.app a₀.enc M.empty) K w

theorem PlainRaw.packet (raw : PlainRaw a₀ q c) (tr : M.mem t δ)
    (kt : M.mem (M.ordered K w) (M.app W t)) (lang : LanguageRow a₀ q t L) :
    M.mem (fitted a₀ c K w) L := by
  have kd := a₀.stages.mono a₀.inc.1.1 (at_top _ _) tr _ kt
  obtain ⟨nm,_⟩ := dictionary a₀.addr a₀.finite a₀.gl (a₀.pool _ kd)
  apply (lang _).mpr
  refine ⟨⟨(a₀.prod _).mpr ⟨_,_,raw.1,nm,rfl⟩,c,names M (M.app a₀.enc M.empty) (M.ordered K w),
    rfl,fun _ _ h => .inl ((name_read.mp h).2.symm ▸ kt)⟩,?_⟩
  intro i h
  exact (a₀.lift _ _ raw.1 nm i).mp h |>.elim (raw.2 i)

theorem PlainRaw.locate (raw : PlainRaw a₀ q c)
    (rd : M.mem ρ δ) (mi : Inaccessible M ρ)
    (kr : M.mem K (M.app W ρ)) (wr : M.mem w (M.app W ρ)) :
    ∃ t L, M.mem t ρ ∧ LanguageRow a₀ q t L ∧ M.mem (fitted a₀ c K w) L := by
  obtain ⟨W',lev⟩ := a₀.stages.restrict a₀.inc.1.1 rd
  have eq := a₀.stages.agree lev a₀.inc.1.1 (below_top rd) (at_top _ _)
  rw [eq] at kr wr
  have z := Rule5.rank_limit_closed_ordered lev mi.1.1 (inaccessible_no_last_rank mi) kr wr
  rw [←eq] at z
  obtain ⟨s,sr,sub⟩ := (a₀.stages.2 _ (below_top rd) _).mp z
  have tr := inaccessible_no_last_rank mi _ sr
  have td := a₀.inc.1.1.1 _ rd _ tr
  have inT := (a₀.stages.2 _ (below_top td) _).mpr ⟨s,at_top _ _,sub⟩
  obtain ⟨L,_,full⟩ := Rule5.original_rank_languages a₀.stages a₀.codes
  obtain ⟨C,cut⟩ := M.cut (M.app L (M.succ s)) (push a₀.free (M.env q))
    (fun v => ∀ j, M.atPair (v 1) (v 0) j → M.mem j (v 2)) (by sets16410)
  have row : LanguageRow a₀ q (M.succ s) C :=
    fun _ => (cut _).trans (and_congr (full _ td _) Iff.rfl)
  exact ⟨_,C,tr,row,raw.packet td inT row⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
