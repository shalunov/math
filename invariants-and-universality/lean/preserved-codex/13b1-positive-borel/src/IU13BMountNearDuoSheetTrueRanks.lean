import IU13BMountNearDuoSheetIssueCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
theorem below_rank (inc : Inaccessible M ρ) (h : levels M ρ W)
    (tr : M.isTrans P) (sub : M.sub (M.app W ρ) P) (tρ : M.mem t ρ) :
    M.mem (M.app W t) P ∧ WideRank M P t (M.app W t) := by
  have o := inc.1.1
  have lim := fun {y} (hy : M.mem y ρ) => Rule5.inaccessible_succ_mem inc hy
  have tb : M.mem (nativeRankFour M t) ρ := lim (lim (lim (lim tρ)))
  have get := native_small_actual_rank_witness o h (below_top tb)
    (show M.sub (M.app W (nativeRankFour M t)) P from fun _ c =>
      sub _ (h.mono o (at_top _ _) tb _ c))
  obtain ⟨H,r,hu,_,su,yu,hm,eq⟩ := get
  have a x (m : M.mem x ρ) := sub _ (h.ordinals o (at_top _ _) x m)
  refine ⟨sub _ ((h.2 _ (at_top _ _) _).mpr ⟨t,tρ,fun _ c => c⟩),
    ⟨H,hu,native_scoped_levels_realizes tr su yu hm (ord_mem o tρ) r,?_⟩,
    _,su,_,a _ (lim (lim tρ)),_,a _ (lim (lim (lim tρ))),_,a _ tb,rfl,rfl,rfl,rfl,ord_mem o tb⟩
  exact eq ▸ (hm.2 _ (at_top _ _)).2

theorem true_ranks (env : Envelope a₁ α ρ τ T j f U μ V P' f') (zd : M.mem z ρ)
    (cut : Inaccessible M z) (lev : levels M z F) (dz : M.mem d z) :
    RankInaccessibleAt M P' z ∧
    M.mem (M.app F z) P' ∧ WideRank M P' z (M.app F z) ∧
    M.mem (M.app F d) P' ∧ WideRank M P' d (M.app F d) := by
  obtain ⟨W',j₀,E',F',H',K,l,r,T',R',G,h,_,_,_,m⟩ := env.tables
  have iss := m.source
  obtain ⟨N,v⟩ := h.restrict iss.cut.1.1 iss.below
  have sub := m.covered
  rw [h.agree v iss.cut.1.1 (below_top iss.below) (at_top _ _)] at sub
  have oz := iss.regular.1.1
  obtain ⟨zu,a⟩ := below_rank iss.regular v env.trans sub zd
  have b := below_rank iss.regular v env.trans sub (oz.1 _ zd _ dz)
  rw [v.agree lev oz (below_top zd) (at_top _ _)] at zu a
  rw [v.agree lev oz (below_top zd) (below_top dz)] at b
  exact ⟨native_rank_inaccessible_true cut lev (env.trans _ zu),zu,a,b⟩
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
