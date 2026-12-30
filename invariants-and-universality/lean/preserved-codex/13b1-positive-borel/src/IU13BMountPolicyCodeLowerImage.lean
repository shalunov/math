import IU13BMountPolicyCodeReference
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

/-- Both truth rows use the same old arguments and the actual lower-level
satisfaction relation. The second row is the projection under the constant
embedding of the very quotient tested in the upper realization. -/
structure LowerImage (a₀ : Materials M δ W θ Tower νL Pool Par)
    (β g q d i α E P T c j a C₀ x C B : M.obj) : Prop where
  map : ShortMap M (M.app Tower (M.succ β)) δ W d α E P T c j
  padded : NativePaddedDcpPrefix M (M.app Tower β) M.omega M.empty q g a
  oldLanguage : LanguageRow a₀ q d C₀
  newLanguage : LanguageRow a₀ q i C
  oldTruth : typeTruth M C₀ (M.app a₀.sats β) a x
  newTruth : typeTruth M C (M.app a₀.sats β) a B
  oldBound : M.mem x (M.power (M.app W α))
  projected : ∀ z, M.mem z C → (M.mem z B ↔ M.mem z (M.app j x))

theorem Extracted.lower_image (it : Extracted a₀ β g q d i α E t p)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β) (qw : M.mem q M.omega)
    (gm : M.Map g M.omega (M.app Tower (M.succ β))) :
    ∃ P T c j a C₀ x C B, LowerImage a₀ β g q d i α E P T c j a C₀ x C B := by
  obtain ⟨P,T,c,j,C₀,x,C,B,short,rows,xb,_,proj⟩ := it.short_read bt db
  obtain ⟨_,_,_,cu,_,vu,_,fr,r₀,r₁⟩ := rows.joint bt db
  obtain ⟨a,cut,v,pk⟩ := it.padded bt db qw gm
  obtain ⟨_,_,_,_,_,_,du,eu,lang,lang',direct,s₀,s₁⟩ :=
    a₀.reference bt db it.inside it.inaccessible it.critical it.above qw cut
  have inc : M.sub (M.app W δ) (M.app Tower (M.succ β)) := by
    rw [← a₀.lev.agree a₀.stages a₀.ord (below_top (below_le a₀.ord bt (below_top db))) (at_top _ _)]
    exact a₀.lev.mono a₀.ord bt (below_top db)
  have tr := a₀.lev.trans a₀.ord bt
  have ru := tr _ (inc _ (parse_raw_rank a₀.inc a₀.stages a₀.sy))
  obtain ⟨rfl,first⟩ := read_row (a₀ := a₀) tr ru fr cu du direct it.target v pk r₀ s₀
  obtain ⟨rfl,second⟩ := read_row (a₀ := a₀) tr ru fr vu eu direct it.target v pk r₁ s₁
  exact ⟨P,T,c,j,a,C₀,x,C,B,short,cut,lang,lang',first,second,xb,proj⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
