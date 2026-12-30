import IU13BMountNearDuoSheetReaderPadRanks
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
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
theorem slice_at_height (cmp : Rows e₁ νH k X d x τ w g h)
    (names : ExactNames e₁) (wood : Woodin M δ)
    (stable : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (bt : M.mem (M.succ νH) (M.succ θ)) (db : M.mem δ νH)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (kw : M.mem k M.omega) (vm : M.Map X k Γ)
    (full : AcrossRanks a₁ (M.succ k) p Witness.query) 
    (cut : Inaccessible M z) (lev : levels M z V) (dz : M.mem d z)
    (rd : M.mem ρ δ) (reg : Inaccessible M ρ) (zr : M.mem z ρ)
    (xr : M.mem τ ρ) (wr : M.mem w (M.app W ρ)) :
    ∃ Y j l r R,
      M.mem Y (M.app W δ) ∧ M.mem j (M.app W δ) ∧
      Derived.Bridge M z V Y j d ρ (M.app W ρ) l r ∧ M.mem R (M.app V z) ∧ M.mem w (M.app j R) ∧
      Link M a₁.codes d (M.succ (M.succ k)) p (M.app a₁.enc M.empty)
        (key a₁ (M.succ k)) (M.app e₁.payload x) R := by
  have sw := M.laws.infinity.1.2 _ kw
  have dr := reg.1.1.1 _ zr _ dz
  obtain ⟨i,ri,id,_,_⟩ := native_actual_cofinal_woodin_bank wood a₁.stages
    (show M.sub M.empty (M.app W δ) from fun _ m => (M.laws.empty_spec _ m).elim) rd
  obtain ⟨α,E,l,l',it⟩ := cmp.move.extract bt db id
  obtain ⟨P,T,c,j,a,C₀,b,C,B,low⟩ := it.lower_image bt db sw cmp.upperMap
  have eq := low.oldLanguage.unique (show LanguageRow a₁ (M.succ k) d (M.app e₁.lang x)
    from e₁.langs _ _ _ cmp.shortMem cmp.shortDom cmp.shortArity)
  subst C₀
  obtain ⟨J,tr⟩ := low.transport bt db it.inside it.inaccessible it.above sw cmp.upperMap cmp.shortTruth
  obtain ⟨f,raised⟩ := tr.raise cf dt dr ri it.above it.inside reg it.inaccessible
  have test := raised.read tr bt db sw dr ri it.above it.inside reg
  obtain ⟨R,sub,hit,ok⟩ := cmp.linked names stable cf dt it.inside bt db gap wr xr tr raised test kw vm full
  obtain ⟨Y,j₀,l₁,l₂,yd,jd,br,rz,m⟩ :=
    across_cut raised tr.lower.map.target it.inside cut lev dz zr wr sub hit
  exact ⟨Y,j₀,l₁,l₂,R,yd,jd,br,rz,m,ok⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
