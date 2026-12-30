import IU13BMountNearDuoSheetReaderActualOverlap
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
theorem higher_cut
    (cr : Crossing e₁ w u p (M.succ (M.succ k)) (triple M β) (M.succ β) args σ g h)
    (stable : Stable a₁) (names : ExactNames e₁) (cf : M.Cofinality θ θ)
    (dt : M.mem δ θ) (wood : Woodin M δ)
    (db : M.mem δ β) (pw : M.mem p M.omega) (kw : M.mem k M.omega)
    (ut : M.mem u e₁.atoms.types) (ud : M.atPair e₁.atoms.domain u d)
    (ua : M.atPair e₁.atoms.arity u (M.succ (M.succ k)))
    (wt : M.mem w e₁.atoms.types) (wd : M.atPair e₁.atoms.domain w τ)
    (wa : M.atPair e₁.atoms.arity w p)
    (old : MovesAt a₁ (M.succ (M.succ β)) τ p g)
    (ind : Indexed M k h) (last : M.app h (M.succ k) = β)
    (high : AcrossCovers a₁ p r (Face.oneDown Branch.query))
    (cut : Inaccessible M z) (lev : levels M z V) (dz : M.mem τ z) (zd : M.mem z δ) :
    ∃ ρ Y j l t R η, M.mem d η ∧ Inaccessible M η ∧ M.mem η ρ ∧ Inaccessible M ρ ∧
      M.mem z ρ ∧ M.mem ρ δ ∧ M.mem u (M.app W ρ) ∧
      M.mem Y (M.app W δ) ∧ M.mem j (M.app W δ) ∧
      Derived.Bridge M z V Y j τ ρ (M.app W ρ) l t ∧ M.mem R (M.app V z) ∧ M.mem u (M.app j R) ∧
      Column M (M.app W τ) r (M.app a₁.enc M.empty) (key a₁ k) (M.app e₁.payload w) R := by
  obtain ⟨η,ηd,large,zη,_,dη,_⟩ := cover_inputs wood (pair_domain e₁.dm wd).2 ud zd
  obtain ⟨ρ,rd,reg,ηr,tr,dr,ur⟩ := cover_inputs wood (pair_domain e₁.dm wd).2 ud ηd
  have zr := reg.1.1.1 _ ηr _ zη
  obtain ⟨i,ri,id,_,_⟩ := native_actual_cofinal_woodin_bank wood a₁.stages
    (show M.sub M.empty (M.app W δ) from fun _ m => (M.laws.empty_spec _ m).elim) rd
  have dh := below_top (below_top db)
  obtain ⟨α,E,l,l',it⟩ := old.extract cr.oldLevel dh id
  obtain ⟨P,T,c,j,a,C₀,b,C,B,low⟩ := it.lower_image cr.oldLevel dh pw cr.fm
  have eq := low.oldLanguage.unique (show LanguageRow a₁ p τ (M.app e₁.lang w)
    from e₁.langs _ _ _ wt wd wa)
  subst C₀
  obtain ⟨J,trans⟩ := low.transport cr.oldLevel dh it.inside it.inaccessible it.above pw cr.fm cr.oldTruth
  obtain ⟨f,raised⟩ := trans.raise cf dt tr ri it.above it.inside reg it.inaccessible
  have test := raised.read trans cr.oldLevel dh pw tr ri it.above it.inside reg
  obtain ⟨R,sub,hit,col⟩ := crossing_column cr stable names cf dt it.inside it.inaccessible it.above
    db pw kw ut ud ua ind last dr ur trans raised test high
  obtain ⟨Y,j₀,l₁,l₂,yd,jd,br,rz,m⟩ :=
    across_cut raised trans.lower.map.target it.inside cut lev dz zr ur sub hit
  exact ⟨ρ,Y,j₀,l₁,l₂,R,η,dη,large,ηr,reg,zr,rd,ur,yd,jd,br,rz,m,col⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
