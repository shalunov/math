import IU13BMountDeriveOuterPlane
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

theorem LanguageRow.widen (s : LanguageRow a₀ q t C₀) (h : LanguageRow a₀ q i C)
    (ti : M.mem t i) (id : M.mem i δ) : M.sub C₀ C := by
  intro p pc
  obtain ⟨⟨cp,c,n,eq,scope⟩,free⟩ := (s _).mp pc
  apply (h _).mpr
  refine ⟨⟨cp,c,n,eq,?_⟩,free⟩
  intro u v edge
  rcases scope _ _ edge with low|rfl
  · exact .inl (a₀.stages.mono a₀.inc.1.1 (below_top id) ti _ low)
  exact .inl (a₀.stages.ordinals a₀.inc.1.1 (below_top id) _ ti)

theorem LanguageRow.smaller (h : LanguageRow a₀ q t C)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β)
    (rd : M.mem ρ δ) (reg : Inaccessible M ρ) (tr : M.mem t ρ) (qw : M.mem q M.omega)
    (cut : NativePaddedDcpPrefix M (M.app Tower β) M.omega M.empty q g a) :
    M.sub C (M.app W ρ) := by
  obtain ⟨_,_,_,_,_,_,_,_,u,_,_,r,_⟩ := a₀.reference bt db rd reg tr tr qw cut
  rw [h.unique u]
  exact r.2.2.1

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
