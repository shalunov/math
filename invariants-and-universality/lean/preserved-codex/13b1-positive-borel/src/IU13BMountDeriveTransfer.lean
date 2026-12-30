import IU13BMountDeriveTable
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

namespace Derived
variable {I' J' D' C' B' d m a' b' n' δ γ : M.obj}

theorem under_shape (e : Elementary M X Y j) (x : FiniteCore M X) (ty : M.isTrans Y)
    (kx : M.mem κ X) (ax : M.mem A X) (sx : M.mem S X) (ux : M.mem U X)
    (p : Shape) (v : ∀ z, Within M κ z → (Hit M A z ↔ p.test M S U z)) :
    ∀ z, Within M (M.app j κ) z → (Hit M (M.app j A) z ↔ p.test M (M.app j S) (M.app j U) z) := by
  let f := fun i : Nat => if i = 4 then κ else if i = 5 then A else S
  have mem i (_ : i < 7) : M.mem (f i) X := by
    unfold f
    split
    · exact kx
    split
    · exact ax
    exact sx
  have test : Adm M (fun N s => Displays M p N (s 4) (s 5) (s 6) (s 7)) :=
    ((member M 0 4).imp (((member M 1 4).imp (((member M 2 4).imp
      ((three_adm M 5 (by decide)).iff (p.adm M 6 7 (by decide) (by decide)))).all 2)).all 1)).all 0
  have q : Displays M p X κ A S U ↔
      Displays M p Y (M.app j κ) (M.app j A) (M.app j S) (M.app j U) :=
    elementary_transfer_parameters e test 7 f ux mem
  exact (displays_iff (x.up e ty) (e.1.2 _ kx).1 (e.1.2 _ ax).1 (e.1.2 _ sx).1
    (e.1.2 _ ux).1).mp (q.mp ((displays_iff x kx ax sx ux).mpr v))

theorem under_void (e : Elementary M X Y j) (x : FiniteCore M X) (ty : M.isTrans Y)
    (kx : M.mem κ X) (sx : M.mem S X) (v : ∀ z, Within M κ z → ¬ Hit M S z) :
    ∀ z, Within M (M.app j κ) z → ¬ Hit M (M.app j S) z := by
  have test : Adm M (fun N s => VoidAt M N (s 4) (s 5)) :=
    ((member M 0 4).imp (((member M 1 4).imp (((member M 2 4).imp
      (three_adm M 5 (by decide)).neg).all 2)).all 1)).all 0
  have q : VoidAt M X κ S ↔ VoidAt M Y (M.app j κ) (M.app j S) :=
    elementary_transfer_parameters e test 5 (fun _ => κ) sx (fun _ _ => kx)
  exact (void_iff (x.up e ty) (e.1.2 _ kx).1 (e.1.2 _ sx).1).mp
    (q.mp ((void_iff x kx sx).mpr v))

end Derived
end IU13B1.Neeman
