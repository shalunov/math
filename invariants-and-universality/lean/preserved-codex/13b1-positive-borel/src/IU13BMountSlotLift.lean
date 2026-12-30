import IU13BMountPolicyCodeOrdered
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


open IU13B1.NativeGstar.Rule5Mount
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection

def Lifted (e : Equipped a₀ Tree Subtype High Cap) (w p τ β f z : M.obj) :=
  ∃ i α E t r P T c j a y C B J,
    M.mem z i ∧ Inaccessible M i ∧
    Extracted a₀ (M.succ (M.succ β)) f p τ i α E t r ∧
    Transport a₀ (M.succ (M.succ β)) f p τ i α E P T c j a (M.app e.lang w) y C B
      (M.app e.payload w) J

theorem Crossing.lift_at
    (step : Crossing e w u p q (triple M β) (M.succ β) args σ f h)
    (wt : M.mem w e.atoms.types) (wd : M.atPair e.atoms.domain w τ)
    (wa : M.atPair e.atoms.arity w p) (stretch : FullStretch e w τ p)
    (wood : Woodin M δ) (db : M.mem δ β) (pw : M.mem p M.omega)
    (zd : M.mem z δ) : Lifted e w p τ β f z := by
  have bt := step.oldLevel
  have dh := below_top (below_top db)
  have moves := stretch.applyAt bt dh step.fm step.oldTruth
  obtain ⟨i,zi,id,ina,_⟩ := native_actual_cofinal_woodin_bank wood a₀.stages
    (show M.sub M.empty (M.app W δ) from fun _ m => (M.laws.empty_spec _ m).elim) zd
  obtain ⟨α,E,t,r,it⟩ := moves.extract bt dh id
  obtain ⟨P,T,c,j,a,C₀,y,C,B,low⟩ := it.lower_image bt dh pw step.fm
  have eq := low.oldLanguage.unique (show LanguageRow a₀ p τ (M.app e.lang w)
    from e.langs w _ _ wt wd wa)
  subst C₀
  obtain ⟨J,work⟩ := low.transport bt dh it.inside it.inaccessible it.above pw step.fm step.oldTruth
  exact ⟨i,α,E,t,r,P,T,c,j,a,y,C,B,J,zi,ina,it,work⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
