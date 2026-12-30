import IU13BMountNearStage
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

open IU13B1.NativeGstar.Rule5Mount
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU16410.ZFCModel.Bank13B2 IU11121.Forcing IU11121.Extension
variable {κ Tree' Subtype' High' Cap' D' T' E' B' : M.obj}

variable {Catalog f₀ : M.obj}

def Reenter (e₁ : Equipped a₁ Tree Subtype High Cap) (r₁ : Loom.GStarRound M) (β g d x ξ w : M.obj) :=
  ∀ z, M.mem z δ → ∃ ρ i α E l p P T c j a b C B J f,
    M.mem z ρ ∧ M.mem d ρ ∧ M.mem ξ ρ ∧ M.mem w (M.app W ρ) ∧ Inaccessible M ρ ∧
    M.mem ρ i ∧ Inaccessible M i ∧ Extracted a₁ β g (M.succ r₁.k) d i α E l p ∧
    Transport a₁ β g (M.succ r₁.k) d i α E P T c j a (M.app e₁.lang x) b C B (M.app e₁.payload x) J ∧
    Raised a₁ α ρ d T j f ∧
    ∀ Z, ∃ μ V P' f', Staged e₁ Z α ρ d T j f μ V P' f' ξ w r₁ ∧
      ReadsUntil a₁ β (M.succ r₁.k) ρ a (M.app e₁.lang x) b (M.app e₁.payload x) J f'

theorem Returned.reenter
    (ans : Returned e₁ f₀ Catalog r₁.k r₁.s r₁.t X d x y ξ w)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (wood : Woodin M δ) (seven : RuleSeven e₁)
    (turn : Turn p₀ h₀ r₁) (exactly : Everywhere e₁ r₁.u)
    (ud : M.atPair e₁.atoms.domain r₁.u d) (cut : Shorter e₁ r₁.k r₁.u d x)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β)
    (gm : M.Map g M.omega (M.app Tower (M.succ β)))
    (truth : Loom.typeTruth M (M.app e₁.lang r₁.u) (M.app a₁.sats (M.succ β)) g (M.app e₁.payload r₁.u)) :
    Reenter e₁ r₁ β g d x ξ w := by
  obtain ⟨_,kw,_,ut,ua,_⟩ := turn.legal
  have sw := M.laws.infinity.1.2 _ kw
  have moves := exactly β bt db _ _ _ ud sw ua gm truth
  obtain ⟨xt,xd,xa,_,rc⟩ := cut
  have gx := upper_short ut xt ua xa ud xd truth rc
  intro z zd
  obtain ⟨ρ,rd,reg,zr,dr,xr,wr⟩ := cover_inputs wood (pair_domain e₁.dm ud).2 ans.dom zd
  obtain ⟨i,ri,id,ina,_⟩ := native_actual_cofinal_woodin_bank wood a₁.stages
    (show M.sub M.empty (M.app W δ) from fun _ m => (M.laws.empty_spec _ m).elim) rd
  obtain ⟨α,E,l,p,it⟩ := moves.extract bt db id
  obtain ⟨P,T,c,j,a,C₀,b,C,B,low⟩ := it.lower_image bt db sw gm
  have eq := low.oldLanguage.unique (show LanguageRow a₁ (M.succ r₁.k) d (M.app e₁.lang x)
    from e₁.langs _ _ _ xt xd xa)
  subst C₀
  obtain ⟨J,tr⟩ := low.transport bt db it.inside it.inaccessible it.above sw gm gx
  obtain ⟨f,raised⟩ := tr.raise cf dt dr ri it.above it.inside reg it.inaccessible
  have test := raised.read tr bt db sw dr ri it.above it.inside reg
  refine ⟨ρ,i,α,E,l,p,P,T,c,j,a,b,C,B,J,f,zr,dr,xr,wr,reg,ri,ina,it,tr,raised,?_⟩
  intro Z
  obtain ⟨μ,V,P',f',stage⟩ := ans.stage cf dt seven kw raised it.inside xr wr Z
  exact ⟨μ,V,P',f',stage,stage.held.read tr bt db it.inside it.inaccessible it.above sw dt test⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
