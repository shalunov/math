import IU13BMountNearGroundLaw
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

variable {Catalog root mark : M.obj}

def provisions (e : Equipped a₀ Tree Subtype High Cap) (Catalog Z : M.obj) :=
  M.ordered Z (M.ordered Catalog (M.ordered e.atoms.high
    (M.ordered e.atoms.cap (M.ordered e.atoms.exceeds (M.ordered a₀.largest
      (M.ordered a₀.inside (M.ordered a₀.inacc a₀.stretch)))))))

theorem next_image (el : Elementary M X P f) (tr : M.isTrans X) (tp : M.isTrans P)
    (nx : M.mem (M.succ n) X) : M.app f (M.succ n) = M.succ (M.app f n) :=
  (transport_local (next_code 0 1) el tr tp 1 (fun _ => n) nx
    (fun _ _ => tr _ nx _ (at_top _ _))).mp rfl

theorem triple_image (el : Elementary M X P f) (tr : M.isTrans X) (tp : M.isTrans P)
    (nx : M.mem (triple M n) X) : M.app f (triple M n) = triple M (M.app f n) := by
  have sx := tr _ nx _ (at_top _ _)
  have kx := tr _ sx _ (at_top _ _)
  unfold triple
  rw [next_image el tr tp nx,next_image el tr tp sx,next_image el tr tp kx]

theorem raw_small (a₀ : Materials M δ W θ Tower νL Pool Par) (td : M.mem τ δ)
    (ina : Inaccessible M τ) : M.mem a₀.F (M.app W τ) := by
  obtain ⟨W',lev⟩ := a₀.stages.restrict a₀.inc.1.1 td
  rw [a₀.stages.agree lev a₀.inc.1.1 (below_top td) (at_top _ _)]
  exact raw_free_rank ina lev (parse_raw_rank ina lev a₀.sy) a₀.rawFree

def OnImage (e₁ : Equipped a₁ Tree Subtype High Cap) (f Catalog Γ νH k s t root mark : M.obj) :=
  Permits M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang) (M.app f e₁.payload)
    (M.app f Catalog) (M.app f Tree) k (M.app f νL) (triple M (M.app f νL))
    (M.succ k) (M.succ (M.succ k)) (M.app f δ) (M.app f e₁.atoms.types) (M.app f e₁.atoms.domain)
    (M.app f e₁.atoms.arity) (M.app f e₁.atoms.high) (M.app f e₁.atoms.cap) (M.app f e₁.atoms.exceeds)
    (M.app f a₁.largest) (M.app f a₁.inside) (M.app f a₁.inacc) (M.app f a₁.stretch)
    root mark (M.app f νH) a₁.F (M.app f Γ) (M.ordered s t)

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
