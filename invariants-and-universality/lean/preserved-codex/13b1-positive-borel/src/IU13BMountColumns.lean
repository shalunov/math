import IU13BMountCommonLabels
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}

/-- A tuple of total input functions at one seed. The length is a
natural number of the ambient model, and the tuple is a set in it. -/
structure Columns (M : ZFCModel.{0}) (Q κ n C : M.obj) : Prop where
  family : M.Map C n Q
  functions : ∀ j, M.mem j n → M.Map (M.app C j) κ Q

def ReadsAt (M : ZFCModel.{0}) (n G C a s : M.obj) :=
  ∀ j, M.mem j n → ev M G (M.app C j) a = M.app s j

namespace Plane
variable (p₀ : Plane M Q κ Λ E F H T R P G)
include p₀

theorem columns (dec : Decoder M Q κ Λ E F l r) (ar : M.mem a Λ)
    (nw : M.mem n M.omega) (ms : M.Map s n P) :
    ∃ c C, M.mem c Λ ∧ Columns M Q κ n C ∧ ReadsAt M n G C c s := by
  obtain ⟨c,cl,t⟩ := p₀.common_label dec ar _ nw _ ms
  obtain ⟨V,k⟩ := M.relate n Q (push s (push G (push κ (push Q (M.env c)))))
    (fun v => M.Map (v 1) (v 4) (v 5) ∧ ∃ x z, M.atPair (v 2) (v 0) x ∧
      z = M.ordered (v 1) (v 6) ∧ M.atPair (v 3) z x) (by sets16410)
  change M.Rel n Q V (fun j f => M.Map f κ Q ∧ ∃ x z, M.atPair s j x ∧
    z = M.ordered f c ∧ M.atPair G z x) at k
  obtain ⟨C,g,h⟩ := select k (by
    intro j jn
    obtain ⟨f,fq,m,_,rfl,a'⟩ := t _ _ (ms.2 _ jn).2
    exact ⟨f,fq,m,_,_,(ms.2 _ jn).2,rfl,a'⟩)
  refine ⟨_,_,cl,⟨g,fun _ i => (h _ i).1⟩,?_⟩
  intro j jn
  obtain ⟨_,_,_,u,rfl,v⟩ := h _ jn
  exact (map_at p₀.map v).trans (map_at ms u).symm
end Plane
end IU13B1.Neeman
