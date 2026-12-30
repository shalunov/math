import IU13BMountNearReach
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

def ExactNames (e : Equipped a₀ Tree Subtype High Cap) :=
  ∀ u d q, M.mem u e.atoms.types → M.atPair e.atoms.domain u d →
    M.atPair e.atoms.arity u (M.succ q) → u = Rule5.token M d q (M.app e.payload u)

theorem product_stock (M : ZFCModel.{0}) (Region δ Codes : M.obj) :
    ∃ Tokens Dom Arity Payload, M.sub Tokens Region ∧ M.Map Dom Tokens δ ∧ M.Map Arity Tokens M.omega ∧
      M.Map Payload Tokens (M.power Codes) ∧
      (∀ u, M.mem u Tokens → ∃ q, M.mem q M.omega ∧ M.atPair Arity u (M.succ q)) ∧
      (∀ d q b, M.mem d δ → M.mem q M.omega → M.sub b Codes → M.mem (Rule5.token M d q b) Region →
        M.mem (Rule5.token M d q b) Tokens ∧ M.atPair Dom (Rule5.token M d q b) d ∧
        M.atPair Arity (Rule5.token M d q b) (M.succ q) ∧ M.atPair Payload (Rule5.token M d q b) b) ∧
      ∀ u, M.mem u Tokens → u = M.ordered (M.app Dom u) (M.ordered (M.app Arity u) (M.app Payload u)) := by
  obtain ⟨Fields,fs⟩ := M.cartesian M.omega (M.power Codes)
  obtain ⟨Full,stock⟩ := M.cartesian δ Fields
  obtain ⟨D,Q,B,dm,qm,bm,decode⟩ := native_variable_dcp_fields fs stock
  obtain ⟨T,cut⟩ := M.cut Full (push Region (push M.omega (M.env Q)))
    (fun p => M.mem (p 0) (p 1) ∧ ∃ i j, M.mem i (p 2) ∧ j = M.succ i ∧ M.atPair (p 3) (p 0) j)
    (by sets16410)
  change ∀ u, M.mem u T ↔ M.mem u Full ∧ M.mem u Region ∧
    ∃ i j, M.mem i M.omega ∧ j = M.succ i ∧ M.atPair Q u j at cut
  have sub : M.sub T Full := fun _ v => ((cut _).mp v).1
  obtain ⟨D',dt,sd⟩ := IU13B.ModelBT.Wadge.restrict_map dm sub
  obtain ⟨Q',qt,sq⟩ := IU13B.ModelBT.Wadge.restrict_map qm sub
  obtain ⟨B',bt,sb⟩ := IU13B.ModelBT.Wadge.restrict_map bm sub
  have read d j b (dd : M.mem d δ) (jw : M.mem j M.omega) (bc : M.mem b (M.power Codes))
      (inT : M.mem (M.ordered d (M.ordered j b)) T) :
      M.atPair D' (M.ordered d (M.ordered j b)) d ∧
      M.atPair Q' (M.ordered d (M.ordered j b)) j ∧
      M.atPair B' (M.ordered d (M.ordered j b)) b := by
    obtain ⟨x,y,z⟩ := decode _ _ _ dd jw bc
    have d₀ := (dt.2 _ inT).2
    have q₀ := (qt.2 _ inT).2
    have b₀ := (bt.2 _ inT).2
    rw [(map_at dm (sd _ d₀)).symm.trans (map_at dm x)] at d₀
    rw [(map_at qm (sq _ q₀)).symm.trans (map_at qm y)] at q₀
    rw [(map_at bm (sb _ b₀)).symm.trans (map_at bm z)] at b₀
    exact ⟨d₀,q₀,b₀⟩
  refine ⟨T,D',Q',B',fun _ h => ((cut _).mp h).2.1,dt,qt,bt,?_,?_,?_⟩
  · intro u ut
    obtain ⟨i,_,iw,rfl,h⟩ := ((cut u).mp ut).2.2
    have q₀ := (qt.2 _ ut).2
    exact ⟨i,iw,((map_at qm (sq _ q₀)).symm.trans (map_at qm h)) ▸ q₀⟩
  · intro d q b dd qw bc inR
    have j := M.laws.infinity.1.2 _ qw
    have pb := (M.laws.power_spec _ _).mpr bc
    have ut := (cut _).mpr ⟨(stock _).mpr ⟨d,_,dd,(fs _).mpr ⟨_,_,j,pb,rfl⟩,rfl⟩,
      inR,q,_,qw,rfl,(decode _ _ _ dd j pb).2.1⟩
    exact ⟨ut,read _ _ _ dd j pb ut⟩
  intro u ut
  obtain ⟨d,x,dd,xf,rfl⟩ := (stock u).mp (sub _ ut)
  obtain ⟨j,b,jw,bc,rfl⟩ := (fs x).mp xf
  obtain ⟨a,c,e⟩ := read d j b dd jw bc ut
  rw [map_at dt a,map_at qt c,map_at bt e]

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
