import IU13BMountPolicyCodeCutImage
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

open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll

theorem LanguageRow.unique (s : LanguageRow a₀ q d C₀) (t : LanguageRow a₀ q d D) :
    C₀ = D := M.laws.ext _ _ fun _ => (s _).trans (t _).symm

theorem LowerImage.language_bounds (h : LowerImage a₀ β g q d i α E P T c j a C₀ x C B)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β)
    (ad : M.mem α δ) (ina : Inaccessible M α) (ia : M.mem i α) (qw : M.mem q M.omega) :
    M.sub C₀ (M.app W α) ∧ M.sub C (M.app W α) := by
  obtain ⟨_,_,_,_,_,_,_,_,s,t,_,r,u⟩ := a₀.reference bt db ad ina h.map.table.2.1 ia qw h.padded
  rw [h.oldLanguage.unique s,h.newLanguage.unique t]
  exact ⟨r.2.2.1,u.2.2.1⟩

theorem small_endomorphism (inc : Inaccessible M δ) (lev : levels M δ W)
    (ad : M.mem α δ) (ina : Inaccessible M α)
    (sub : M.sub C (M.app W α)) (jm : M.Map J C C) : M.mem J (M.power (M.app W α)) := by
  obtain ⟨v,vh⟩ := lev.restrict inc.1.1 ad
  have eq := lev.agree vh inc.1.1 (below_top ad) (at_top _ _)
  rw [eq] at sub ⊢
  apply (M.laws.power_spec _ _).mpr
  intro p pj
  obtain ⟨a,ac,rfl⟩ := jm.1 p pj
  have h := sub _ ac
  exact Rule5.rank_pair_mem ina vh (Rule5.rank_pair_mem ina vh h h)
    (Rule5.rank_pair_mem ina vh h (sub _ (jm.2 _ ac).1))

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
