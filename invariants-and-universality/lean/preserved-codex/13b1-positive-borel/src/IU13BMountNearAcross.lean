import IU13BMountNearQuery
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

def AcrossCovers (a₀ : Materials M δ W θ Tower νL Pool Par) (q c : M.obj) (Q : LocalQuery) :=
  PlainRaw a₀ q c ∧
  ∀ β, M.mem β (M.succ θ) → M.mem δ β →
    ∀ key, M.mem key (M.app W δ) → ∀ g, M.Map g M.omega (M.app Tower β) →
    (M.atPair (M.app a₀.sats β) (code M c (M.app a₀.enc M.empty) key) g ↔
      CoversFront M (M.app Tower β) δ key q g Q)

theorem Materials.compile_cover (a₀ : Materials M δ W θ Tower νL Pool Par)
    {Q : LocalQuery} (law : EncodableQuery Q) (qw : M.mem q M.omega) :
    ∃ c, AcrossCovers a₀ q c Q := by
  obtain ⟨X,h,ps⟩ := a₀.spectrum
  obtain ⟨k,N,s,nd⟩ := ps.dictionaries
  obtain ⟨e,z₀⟩ := Rule5.Frame.blank s.sy s.ident
  obtain ⟨b,m,i,t,_,_,im,read⟩ := ps.cover_query nd law s qw _ _ z₀
  have final := read b m t (fun _ _ _ _ => Iff.rfl)
  let z := M.app a₀.enc M.empty
  have key t (td : M.mem t (M.app W δ)) := (nd _).mpr ⟨t,td,rfl⟩
  obtain ⟨U,S,us⟩ := ps.nonempty
  have low := ps.lev.ordinals ps.inc.1.1 (at_top _ _) _
    (ps.inc.1.1.1 _ ps.inc.2.1 _ M.laws.infinity.1.1)
  refine ⟨Rule5.Frame.raw M b k i,⟨Rule5.Frame.root s.sy s.ident t (M.omega_ord.1 _ t.1 _ im),
    (final U S us _ (key _ low)).2⟩,?_⟩
  intro β bt db v vd g gm
  have u := (h _ _).mpr ⟨β,bt,db,(a₀.satMap.2 _ bt).2,rfl⟩
  have r := (final _ _ u _ (key _ vd)).1 _ gm
  have edge : M.app (Rule5.HistoryMark.names M z v) z = v := map_at (name_map vd) (name_read.mpr ⟨rfl,rfl⟩)
  exact r.trans (by change CoversFront M _ _ (M.app (Rule5.HistoryMark.names M z v) z) _ _ _ ↔ _; rw [edge])

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
