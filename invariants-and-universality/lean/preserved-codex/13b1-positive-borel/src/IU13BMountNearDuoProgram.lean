import IU13BMountNearDuoGuarded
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

def Symbol (a₀ : Materials M δ W θ Tower νL Pool Par) (c K d : M.obj) :=
  M.ordered c (dict a₀ K d)

def ProgramAt (a₀ : Materials M δ W θ Tower νL Pool Par) (q c : M.obj) (Q : Contract) :=
  PlainRaw a₀ q c ∧
    ∀ β, M.mem β (M.succ θ) → M.mem δ β → ∀ K d, M.mem K (M.app W δ) →
      M.mem d (M.app W δ) → ∀ g, M.Map g M.omega (M.app Tower β) →
      (M.atPair (M.app a₀.sats β) (Symbol a₀ c K d) g ↔ Checks M (M.app Tower β) δ K d q g Q)

theorem program (a₀ : Materials M δ W θ Tower νL Pool Par) {Q : Contract}
    (law : Coded Q) (qw : M.mem q M.omega) : ∃ c, ProgramAt a₀ q c Q := by
  obtain ⟨X,k,N,spec,nm,st,⟨U,S,us⟩,col⟩ := available a₀
  obtain ⟨e,z⟩ := Rule5.Frame.blank st.sy st.ident
  obtain ⟨b,m,i,t,_,_,im,read⟩ := guarded law qw nm st col _ _ z
  have final := read b m t (fun _ _ _ _ => Iff.rfl)
  have arg (K d) (kd : M.mem K (M.app W δ)) (dd : M.mem d (M.app W δ)) :=
    (nm _).mpr ⟨K,d,kd,dd,rfl⟩
  refine ⟨Rule5.Frame.raw M b k i,⟨Rule5.Frame.root st.sy st.ident t (M.omega_ord.1 _ t.1 _ im),
    (final U S us _ (arg _ _ a₀.parδ a₀.varδ)).2⟩,?_⟩
  intro β bt db K d kd dd g gm
  have u := (spec _ _).mpr ⟨β,bt,db,(a₀.satMap.2 _ bt).2,rfl⟩
  have r := (final _ _ u _ (arg _ _ kd dd)).1 _ gm
  obtain ⟨_,left,right⟩ := pair_dict a₀ (a₀.pool _ kd) (a₀.pool _ dd)
  dsimp only at r
  rw [left,right] at r
  exact r

end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
