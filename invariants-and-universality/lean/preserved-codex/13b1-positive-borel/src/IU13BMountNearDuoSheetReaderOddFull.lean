import IU13BMountNearDuoSheetReaderOddEdge
import IU13BMountNearDuoSheetReaderOddCompose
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

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d (M.app V μ) u τ₀ w₀ D K left right)

variable {Aₛ Bₛ : Snapshot M}

variable (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)

variable {l : M.obj} {Cₛ : Snapshot M}
variable (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)

variable {π G₁ H₁ P₁ : M.obj}

variable (ex : Execution p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀ D K left right z r U p G)
variable (sel : Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G n Aₛ Bₛ P F H g v ξ π)

variable (it : Iterated M Clock (M.app V μ) U G L O J T A F)

variable {A₀ F₀ R₀ : M.obj}

variable (book : OddBook M Clock U I W' R₀)
variable (odd : MarkOdd M Clock I)

variable (start : Current.At M Tree M.empty M.empty M.empty)

include ex it book odd start
theorem Execution.growing : ∀ j, M.mem j M.omega → RowGrowthAt M L O J I W' j := by
  have live := Execution.display ex it book odd start
  obtain ⟨_,_,keep⟩ := Execution.even_drop ex it odd
  have entry {j} (a : M.mem j I) := OddBook.member ex it book odd start a
  have tree := it.grove
  refine strong_dates (P := RowGrowthAt M L O J I W') (growth_code ex.ok L O J I W') ?_
  intro j jw ih i f line ii
  rcases line.view with ⟨rfl,_⟩|⟨_,nz,g,prev,comp⟩
  · exact .inl rfl
  have kw := prev.target
  have ki : M.mem (M.app O j) I := by
    rcases tree.dates _ kw i g prev with edge|e
    · exact keep _ _ ii ((it.full.strict _ _).mpr ⟨edge,_,prev⟩)
    rwa [←e]
  have next := Execution.immediate_rows ex it book odd start jw nz ki
  have ki' := tree.parent j jw nz
  right
  rcases ih _ ki' i g prev ii with e|z
  · subst i
    have same := (prev.view.resolve_right (fun a => a.1 rfl)).2
    have eq := M.map_ext line.map (tree.edge _ jw).1
      (fun x hx => by rw [comp _ hx,same.2 _ hx])
    rwa [eq]
  obtain ⟨a,h⟩ := it.full.tree.arrow _ _ M.laws.infinity.1.1 kw
    (.inr (it.root _ kw (fun e => odd.zero (e ▸ ki))))
  obtain ⟨s,t,u,r,_⟩ := live _ a ki h
  exact z.trans next prev (tree.trans _ line.1) (tree.trans _ kw) (tree.trans _ jw)
    (tree.edge _ jw) comp (entry ii) (entry ki) ⟨s,t,u,r⟩

theorem Execution.odd_rows : Current.OddRows M L T A I W' R₀ Tree p := by
  obtain ⟨_,_,keep⟩ := Execution.even_drop ex it odd
  refine ⟨odd.zero,?_,?_,book.1,?_,?_,keep,?_⟩
  · rw [it.base]; exact ex.tape.2.2
  · rw [it.base]; exact ex.tape.2.1
  · intro i ii
    exact it.root _ (odd.located it.net.clk _ ii) (fun e => odd.zero (e ▸ ii))
  · intro i f ii ar
    obtain ⟨s,t,u,r,b,h,_⟩ := Execution.display ex it book odd start _ _ ii ar
    exact ⟨s,t,u,r,b,h⟩
  intro i j f s t u a b c ii ij ar
  have line := (it.full.index _ _ _).mp ar
  have lt := it.order _ _ ij
  exact ((Execution.growing ex it book odd start j line.target i f line ii).resolve_left
    (fun e => not_self M _ (e ▸ lt))) s t u a b c
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

