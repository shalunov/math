import IU13BMountNearReturn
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

def Marker (N : ZFCModel.{0}) (Types Pay T q p : N.obj) :=
  ∀ w, N.mem w Types → N.atPair T w q → ∀ b, N.atPair Pay w b → N.mem p b

theorem marker_code (Types Pay T q p : Nat) :
    Scope.codesIn (fun N _ r => Marker N (r Types) (r Pay) (r T) (r q) (r p)) := by
  refine Scope.ciChange (Scope.ciBall Types (Scope.ciImp (Scope.ciEntry (T+1) 0 (q+1))
    (Scope.ciAll (Scope.ciImp (Scope.ciEntry (Pay+2) 1 0)
    (Scope.ciMem (p+2) 0))))) ?_
  intro N U tr r mem
  exact ⟨fun h w wt e b wb => h w wt e b (ordered_parts tr (tr _ (mem Pay) _ wb)).2 wb,
    fun h w wt e b _ wb => h w wt e b wb⟩

theorem lift_marker {Types Pay T q p : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem Types X) (h1 : M.mem Pay X) (h2 : M.mem T X) (h3 : M.mem q X) (h4 : M.mem p X)
    (law : Marker M Types Pay T q p) :
    Marker M (M.app f Types) (M.app f Pay) (M.app f T) (M.app f q) (M.app f p) := by
  let row : Nat → M.obj := push Types (push Pay (push T (push q (fun _ => p))))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (push_read h3 (fun _ => h4))))
  exact (transport_local (marker_code 0 1 2 3 4) el tx tp 4 row h4 (fun i _ => valid i)).mp law

variable (env : Envelope a₁ α ρ τ T j f U μ V P' f')
    (reg : Regional M δ W (M.app Tower θ) P τ ρ f)
include env reg

theorem return_mark (cf : M.Cofinality θ θ)
    (qw : M.mem q M.omega) (rm : M.mem R (M.app V μ))
    (plain : Plain M a₁.rawStock a₁.free M.empty q p) (pc : M.mem p a₁.codes)
    (law : ∀ v, M.mem v e₁.atoms.types → (M.atPair R v q ↔ M.mem p (M.app e₁.payload v)))
    (wt : M.mem w e₁.atoms.types) (edge : Entered e₁ f' d q w)
    (hit : M.atPair (M.app f' R) w q) : M.atPair R w q := by
  obtain ⟨_,cx,sx,_,_,px,_⟩ := reg.tables e₁ cf
  have base : Marker M e₁.atoms.types e₁.payload R q p := by
    intro v vt h b vb
    rw [←map_at e₁.pm vb]
    exact (law v vt).mp h
  have tr := env.lev.trans env.cf.1.1 (at_top _ _)
  have val := lift_marker env.arrow tr env.trans (env.includes _ sx) (env.includes _ px) rm
    (env.includes _ (reg.src.trans _ reg.src.nat _ qw)) (env.includes _ (reg.src.trans _ cx _ pc)) base
  rw [env.natural reg qw,env.plain reg plain] at val
  exact (law w wt).mpr (val w edge.1 hit _ edge.2.2.2)

theorem return_checks (cf : M.Cofinality θ θ) (seven : RuleSeven e₁)
    (qw : M.mem q M.omega) (wt : M.mem w e₁.atoms.types) (edge : Entered e₁ f' d q w)
    (hx : M.mem e₁.atoms.high (M.app V μ)) (cx : M.mem e₁.atoms.cap (M.app V μ))
    (hh : M.atPair (M.app f' e₁.atoms.high) w q) (ch : M.atPair (M.app f' e₁.atoms.cap) w q) :
    M.atPair e₁.atoms.high w q ∧ M.atPair e₁.atoms.cap w q := by
  obtain ⟨_,_,sched,_,switches⟩ := seven
  obtain ⟨p,b,key,_,pm,bm,ph,pc,_⟩ := sched _ qw
  exact ⟨return_mark env reg cf qw hx ph pm (fun _ h => (switches _ _ h qw _ _ key).1) wt edge hh,
    return_mark env reg cf qw cx pc bm (fun _ h => (switches _ _ h qw _ _ key).2) wt edge ch⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
