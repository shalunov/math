import IU13BMountNearDuoSheetRegister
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
variable {q₀ f₀ : M.obj}
theorem Link.rows
    (decl : Link M C d (M.succ q) p z K b R) (qw : M.mem q M.omega) (dd : M.mem d δ)
    (codes : M.sub C a₁.codes) (small : M.sub R (M.app W δ)) :
    RowsFor M R e₁.atoms.types e₁.atoms.domain e₁.atoms.arity e₁.payload d (M.succ q) := by
  intro v vr
  obtain ⟨n,nd,B,sub,eq,_⟩ := decl _ vr
  have nd' := a₁.inc.1.1.1 _ dd _ nd
  change v = Rule5.token M n q B at eq
  obtain ⟨vt,vd,va,vb⟩ := e₁.tokens n q B nd' qw (fun _ h => codes _ (sub _ h)) (eq ▸ small _ vr)
  subst v
  exact ⟨vt,va,n,nd,vd,B,vb,rfl⟩

theorem RowsFor.enter
    (rows : RowsFor M R e₁.atoms.types e₁.atoms.domain e₁.atoms.arity e₁.payload d (M.succ q))
    (el : Elementary M Z P f) (tz : M.isTrans Z) (tp : M.isTrans P)
    (rx : M.mem R Z) (tx : M.mem e₁.atoms.types Z) (dx : M.mem e₁.atoms.domain Z)
    (ar : M.mem e₁.atoms.arity Z) (py : M.mem e₁.payload Z) (dd : M.mem d Z)
    (sx : M.mem (M.succ q) Z) (fx : M.app f (M.succ q) = M.succ q)
    (eq : w = Rule5.token M ξ q (M.app e₁.payload w)) (hit : M.mem w (M.app f R)) :
    Entered e₁ f ξ q w ∧ M.mem ξ (M.app f d) := by
  have law := lift_rowsFor el tz tp rx tx dx ar py dd sx rows
  rw [fx] at law
  obtain ⟨wt,wa,i,id,wd,b,wb,word⟩ := law _ hit
  obtain ⟨e,h⟩ := ordered_inj (M := M) (eq.symm.trans word)
  have h' := (ordered_inj (M := M) h).2
  subst i b
  exact ⟨⟨wt,wd,wa,wb⟩,id⟩
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
