import IU13BMountNearDuoSheetReaderLogged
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}

theorem index_split (_ok : DefaultEmpty M) (nw : M.mem n M.omega) :
    n = M.empty ∨ ∃ m, M.mem m M.omega ∧ n = M.succ m := by
  have code : CodeWith M (fun s => s 0 = M.empty ∨ ∃ m, M.mem m M.omega ∧ s 0 = M.succ m) := by
    playcode _ok
  exact code.induct (M.env M.empty) (.inl rfl) (fun m mw _ => .inr ⟨m,mw,rfl⟩) n nw

theorem origin_before (iw : M.mem i M.omega) : M.mem M.empty (M.succ i) := by
  have ew := M.laws.infinity.1.1
  rcases ord_compare (ord_mem M.omega_ord ew) (ord_mem M.omega_ord iw) with l|h
  · exact (M.mem_succ _ _).mpr (.inr (M.laws.ext _ _ fun _ => ⟨fun u =>
      (M.laws.empty_spec _ u).elim,l _⟩))
  exact below_top h

theorem Draw.redate (clk : HistoryMark.GStarBinaryClock M Clock)
    (iw : M.mem i M.omega) (bit : ∀ j, M.mem j (M.succ i) → (M.mem j z ↔ M.mem j z₁))
    (cur : StateAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ n q)
    (le : M.mem (M.succ n) (M.succ (M.succ (M.app Clock i))))
    (draw : Draw M Clock K z q y) : Draw M Clock K z₁ q y := by
  obtain ⟨a,X,f,h,j,ms,ls,cs,r,rfl,_,date,_,_⟩ := cur
  obtain ⟨x,p,m,b,o,eq,rp,inp,eqo,out⟩ := draw
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
  have em := rp.unique ⟨X,f,h,j,ms,ls,cs,r,rfl,date.symm⟩
  refine ⟨_,_,_,_,_,rfl,rp,⟨inp.1,inp.2.trans ?_⟩,eqo,out⟩
  have eqbit (j) (jw : M.mem j M.omega) (e : m = M.app Clock j) :=
    bit j (clock_before clk iw jw (by rw [←e,em]; exact le))
  exact ⟨fun ⟨k,kw,e,h⟩ => ⟨k,kw,e,(eqbit k kw e).mp h⟩,
    fun ⟨k,kw,e,h⟩ => ⟨k,kw,e,(eqbit k kw e).mpr h⟩⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

