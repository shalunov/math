import IU13BMountNearDuoSheetReaderLiftTest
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
variable {Λ Ψ Δ Ξ Φ Φ' Ω' Υ P₀ Q X₀ Y₀ A₀ B₀ Q₀ W₁ R₀ U₀ V₀ Y' : M.obj}


def Captured (M : ZFCModel.{0}) (X Q I D t : M.obj) :=
  ∃ n k S U E, t = M.ordered n k ∧ M.mem n M.omega ∧ codes M n X S ∧ codes M n Q U ∧
    PairedTest M n X Q S U D E ∧ M.atPair I k (M.ordered n E)

def Directory (M : ZFCModel.{0}) (X Q I H : M.obj) :=
  ∀ D t, M.atPair H D t ↔ Captured M X Q I D t

theorem directory_code (ok : DefaultEmpty M) (X Q I : M.obj) :
    CodeWith M (fun r => Captured M X Q I (r 1) (r 0)) := by
  have c : CodeWith M (fun r => ∃ x q, x = X ∧ q = Q ∧ Captured M x q I (r 1) (r 0)) := by
    unfold Captured PairedTest Large.codes
    playcode ok
    all_goals apply code_closed ok
  exact c.congr (fun _ => ⟨fun ⟨_,_,rfl,rfl,h⟩ => h,fun h => ⟨_,_,rfl,rfl,h⟩⟩)

theorem directory (ok : DefaultEmpty M) (ix : Calculus.TruthCodes M P Q B I)
    (inc : Inaccessible M d) (v : levels M d V)
    (xb : M.mem X (M.app V d)) (bb : M.mem B (M.app V d)) :
    ∃ H, M.mem H (M.app V d) ∧ Directory M X Q I H := by
  have cf := inc.2.2.1
  have wd := inc.2.1
  have wx := Rule5.rank_omega_mem inc v
  obtain ⟨S,s⟩ := M.cartesian M.omega X
  obtain ⟨T,t⟩ := M.cartesian M.omega B
  have l := limit_graph cf wd v wx xb (G := S) (fun _ a => (s _).mp a)
  have r := limit_graph cf wd v wx bb (G := T) (fun _ a => (t _).mp a)
  have left := limit_power cf wd v (limit_power cf wd v l)
  obtain ⟨H,h⟩ := CodeWith.rel (Q := Captured M X Q I) (directory_code ok X Q I)
    (M.power (M.power S)) T
  refine ⟨H,limit_graph cf wd v left r h.1,fun D a => ⟨fun b => (relation_extent h b).2.2,?_⟩⟩
  intro b
  obtain ⟨n,k,C,U,E,e,nw,c,u,p,z⟩ := id b
  have kb := (ix.typed _ _ _ z).1
  have atT := (t _).mpr ⟨_,_,nw,kb,e⟩
  refine (h.2 _ _ ((M.laws.power_spec _ _).mpr ?_) atT).mpr b
  intro F fd
  have m := (c _).mp ((PairedTest.parts c u p).1 _ fd)
  apply (M.laws.power_spec _ _).mpr
  intro y yf
  obtain ⟨i,hi,rfl⟩ := m.1 _ yf
  exact (s _).mpr ⟨_,_,M.omega_ord.1 _ nw _ hi,(m.2 _ hi).1,rfl⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


