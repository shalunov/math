import IU13BMountPolicyCodeCertificate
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

def FixedRow (a₀ : Materials M δ W θ Tower νL Pool Par) (β α d q f B : M.obj) :=
  let Low := M.app Tower β
  let U := M.app Tower (M.succ β)
  let Small := M.app W α
  ∃ p S C, M.mem p Low ∧ M.mem S U ∧ M.mem C U ∧ M.mem B U ∧
    Rule5.Scope.Valid M U Low Small M.omega M.empty M.one p ∧ Packs M Low Small p f ∧
    RankedRows M U Low Small M.omega M.empty M.one M.two
      (tag M 3) (tag M 4) (tag M 5) (tag M 6) (tag M 7)
      Par a₀.var a₀.main δ a₀.rawStock a₀.F a₀.enc q p S d (M.app W d) C B

theorem LanguageRow.certify (lang : LanguageRow a₀ q d C₀)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β)
    (ad : M.mem α δ) (ina : Inaccessible M α) (da : M.mem d α)
    (qw : M.mem q M.omega) (cut : NativePaddedDcpPrefix M (M.app Tower β) M.omega M.empty q g a)
    (truth : typeTruth M C₀ (M.app a₀.sats β) a B) :
    FixedRow a₀ β α d q a B := by
  obtain ⟨_,lev⟩ := a₀.stages.1
  obtain ⟨_,P,_,_,pc⟩ := Rule5.dcp_packet_product a₀.prod a₀.lift q
  obtain ⟨L,_,allL⟩ := Rule5.native_ordinary_rank_languages (Pack := a₀.codes) lev
  obtain ⟨Lq,lm,allQ⟩ := Rule5.native_ordinary_rank_languages (Pack := P) lev
  have full t (td : M.mem t δ) := allL t (below_top td)
  have clip t (td : M.mem t δ) z : M.mem z (M.app Lq t) ↔
      M.mem z (M.app L t) ∧ Rule5FreeInPrefix M a₀.free z q := by
    rw [allQ _ (below_top td),pc,full _ td]
    exact ⟨fun ⟨⟨x,y⟩,z⟩ => ⟨⟨x,z⟩,y⟩,fun ⟨⟨x,y⟩,z⟩ => ⟨⟨x,z⟩,y⟩⟩
  have language t (ta : M.mem t α) : LanguageRow a₀ q t (M.app Lq t) := by
    have td := a₀.inc.1.1.1 _ ad _ ta
    intro z
    rw [clip t td,full t td]
  obtain ⟨_,prod⟩ := M.cartesian P (M.succ δ)
  obtain ⟨lower,_,_,_,low,_⟩ := Rule5.actual_rank_type_bank (S := M.app a₀.sats β) (a := a) lm prod
  have bθ := below_top (below_le a₀.ord bt (at_top _ _))
  obtain ⟨_,_,part,pr,_,lift,small,_,direct⟩ :=
    frozen_two_ranks a₀.inc a₀.stages a₀.ord a₀.lev bt db a₀.sy a₀.finite a₀.addr.enc
      a₀.pool a₀.prod a₀.lift full a₀.gl a₀.dec (a₀.ev _ _ bt (a₀.satMap.2 _ bt).2)
      (a₀.ev _ _ bθ (a₀.satMap.2 _ bθ).2)

  obtain ⟨f,T,fl,tu,valid,pk,_,cu,bu,_,_,row,_⟩ :=
    actual_lower_rows a₀.inc a₀.stages a₀.ord a₀.lev bt db ad ina da da a₀.sy part a₀.addr.enc
      (fun _ z => z) pr lift small clip qw cut (fun t td => low t (below_top td)) a₀.gl direct
  have same : B = M.app lower d := by
    rw [lang.unique (language d da)] at truth
    exact M.laws.ext _ _ fun z => (truth z).trans (low d (below_top (a₀.inc.1.1.1 _ ad _ da)) z).symm
  rw [same]
  exact ⟨f,T,_,fl,tu,cu,bu,valid,pk,row⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
