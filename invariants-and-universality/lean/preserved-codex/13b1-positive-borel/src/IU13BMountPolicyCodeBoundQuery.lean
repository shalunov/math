import IU13BMountPolicyCodeNormalize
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

theorem AcrossRanks.lift {RQ : LocalQuery} (col : AcrossRanks a₁ q p RQ)
    (bt : M.mem β (M.succ θ)) (db : M.mem δ β) (gm : M.Map g M.omega (M.app Tower β))
    (kd : M.mem K (M.app W δ)) (wd : M.mem w (M.app W δ)) :
    M.atPair (M.app a₁.sats β) (fitted a₁ p K w) g ↔
      PacksFront M (M.app Tower β) δ (M.ordered K w) q g RQ :=
  col.2 β bt db _ (Rule5.rank_limit_closed_ordered a₁.stages a₁.inc.1.1
    (inaccessible_no_last_rank a₁.inc) kd wd) g gm

theorem Column.query {RQ : LocalQuery} (col : Column M e₁.atoms.types p (M.app a₁.enc M.empty) K y R)
    (full : AcrossRanks a₁ q p RQ) (lang : LanguageRow a₁ q d C₀)
    (bt : M.mem β (M.succ θ)) (db : M.mem δ β) (dd : M.mem d δ)
    (gm : M.Map g M.omega (M.app Tower β)) (old : typeTruth M C₀ (M.app a₁.sats β) g y)
    (kd : M.mem K (M.app W d)) (h : M.mem w R) :
    M.mem w e₁.atoms.types ∧ M.mem w (M.app W d) ∧
      PacksFront M (M.app Tower β) δ (M.ordered K w) q g RQ := by
  obtain ⟨wt,b⟩ := (col _).mp h
  obtain ⟨pc,pass⟩ := (old _).mp b
  have ans := (full.lift bt db gm (a₁.stages.mono a₁.inc.1.1 (at_top _ _) dd _ kd) (e₁.sub _ wt)).mp pass
  obtain ⟨⟨_,c,m,eq,scope⟩,_⟩ := (lang _).mp pc
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
  have key := scope _ _ (name_read.mpr ⟨rfl,rfl⟩)
  have low := key.resolve_right (fun e => pair_not_transitive (M := M) K w (e.symm ▸ (ord_mem a₁.inc.1.1 dd).1))
  exact ⟨wt,(ordered_parts (a₁.stages.trans a₁.inc.1.1 (below_top dd)) low).2,ans⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
