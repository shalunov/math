import IU13BMountPolicyRecord
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

variable {𝓔 : ZFCModel.{0}} {ι : Inclusion M 𝓔}
variable (q : Ground M δ W Clock)

/-- Only literal membership tests on ground tables occur here. The same
assignment and semantics will be used at the returned token. -/
def Row (M : ZFCModel.{0})
    (Types Dom Ar Elastic Exceeds Lang Payload Sat g j t a w mark d y : M.obj) :=
  ∃ u z C B, z = M.ordered t u ∧ y = M.ordered j z ∧ M.mem u Types ∧
    M.atPair Dom u d ∧ M.atPair Ar u a ∧ M.mem u Elastic ∧ M.atPair Exceeds u w ∧
    M.atPair Lang u C ∧ M.atPair Payload u B ∧ M.mem mark C ∧
    (∀ c, M.mem c B ↔ M.mem c C ∧ M.atPair Sat c g)

variable {Lang Sat mark : M.obj}

theorem Ground.offer_table (j t a w Lang Sat g mark : M.obj) :
    ∃ R, M.Rel δ (M.app W δ) R
      (Row M q.atoms.types q.atoms.domain q.atoms.arity q.atoms.elastic q.atoms.exceeds
        Lang q.payload Sat g j t a w mark) := by
  exact M.relate δ (M.app W δ)
    (push q.atoms.types (push q.atoms.domain (push q.atoms.arity (push q.atoms.elastic
      (push q.atoms.exceeds (push Lang (push q.payload (push Sat (push g (push j
      (push t (push a (push w (M.env mark))))))))))))))
    (fun s => Row M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 11)
      (s 12) (s 13) (s 14) (s 15) (s 0) (s 1)) (by unfold Row; sets16410)

def Issued (q : Ground M δ W Clock) (Lang Sat g a w mark d u : M.obj) :=
  M.mem u q.atoms.types ∧ M.atPair q.atoms.domain u d ∧ M.atPair q.atoms.arity u a ∧
    M.mem u q.atoms.elastic ∧ M.atPair q.atoms.exceeds u w ∧
    M.mem mark (M.app Lang u) ∧ typeTruth M (M.app Lang u) Sat g (M.app q.payload u)

end Policies
end Arena
end IU13B1.Neeman
