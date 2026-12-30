import IU13BMountNearDuoSheetReaderNumbered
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

theorem numbering_fixed (plan : NumberedBelow M X i B)
    (el : Elementary M X P g) (tx : M.isTrans X) (tp : M.isTrans P)
    (oi : M.Ordinal i) (ix : M.mem i X)
    (tr : M.isTrans B) (bx : M.mem B X) (fix : ∀ a, M.mem a i → M.app g a = a)
    (xb : M.mem x B) : M.app g x = x := by
  apply Classical.byContradiction
  intro moved
  obtain ⟨D,cut⟩ := M.cut B (M.env g) (fun u => ¬M.atPair (u 1) (u 0) (u 0)) (by sets16410)
  change ∀ a, M.mem a D ↔ M.mem a B ∧ ¬M.atPair g a a at cut
  have xd := (cut _).mpr ⟨xb,fun hit => moved (map_at el.1 hit)⟩
  obtain ⟨y,yd,least⟩ := M.laws.foundation D (fun e => M.laws.empty_spec _ (e ▸ xd))
  obtain ⟨yb,miss⟩ := (cut _).mp yd
  have yx := tx _ bx _ yb
  have old z (zy : M.mem z y) : M.app g z = z := by
    have zb := tr _ yb _ zy
    exact map_at el.1 (Classical.byContradiction fun n => least z zy ((cut _).mpr ⟨zb,n⟩))
  obtain ⟨a,ai,F,fx,fm,all⟩ := plan _ yb
  have ax := tx _ ix _ ai
  have map := image_map el tx tp ax yx fx fm
  have cover : ∀ z, M.mem z (M.app g y) → ∃ k, M.mem k (M.app g a) ∧ M.atPair (M.app g F) k z :=
    (transport_local (Scope.ciBall 0 (Scope.ciBex 2 (Scope.ciEntry 4 0 1))) el tx tp 2
      (push y (fun _ => a)) fx (fun j _ => push_read yx (fun _ => ax) j)).mp all
  have eq : M.app g y = y := by
    apply M.laws.ext
    intro z
    constructor
    · intro zy
      obtain ⟨k,ka,hit⟩ := cover _ zy
      rw [fix _ ai] at ka
      obtain ⟨v,entry⟩ := fm.2 _ ka
      have img := image_entry el tx tp fx entry
      rw [fix _ (oi.1 _ ai _ ka),old _ v] at img
      rw [←map_at map hit,map_at map img]
      exact v
    intro zy
    have p := image_mem el tx tp yx zy
    rwa [old _ zy] at p
  apply miss
  have m := (el.1.2 _ yx).2
  rwa [eq] at m

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
