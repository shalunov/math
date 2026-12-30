import IU13BMountDeriveTransfer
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

theorem under_order (e : Elementary M X Y j) (x : FiniteCore M X) (ty : M.isTrans Y)
    (kx : M.mem κ X) (sx : M.mem S X)
    (v : ∀ i b, M.mem i κ → M.mem b κ → (M.atPair S i b ↔ M.mem i b)) :
    ∀ i b, M.mem i (M.app j κ) → M.mem b (M.app j κ) →
      (M.atPair (M.app j S) i b ↔ M.mem i b) := by
  have test : Adm M (fun N s => OrderAt M N (s 4) (s 5)) :=
    ((member M 0 4).imp (((member M 1 4).imp
      ((graphIn_adm_wide M 8 5 0 1 (by decide) (by decide) (by decide)).iff (member M 0 1))).all 1)).all 0
  have q : OrderAt M X κ S ↔ OrderAt M Y (M.app j κ) (M.app j S) :=
    elementary_transfer_parameters e test 5 (fun _ => κ) sx (fun _ _ => kx)
  exact (order_iff ty (e.1.2 _ kx).1 (e.1.2 _ sx).1).mp
    (q.mp ((order_iff x.trans kx sx).mpr v))

theorem under_projection (e : Elementary M X Y j) (x : FiniteCore M X) (ty : M.isTrans Y)
    (kx : M.mem κ X) (sx : M.mem S X) (ux : M.mem U X) (v : BPr M κ S U) :
    BPr M (M.app j κ) (M.app j S) (M.app j U) := by
  have test : Adm M (fun N s => ProjectAt M N (s 4) (s 5) (s 6)) :=
    ((member M 0 4).imp (((member M 1 4).imp
      ((graphIn_adm_wide M 8 5 0 1 (by decide) (by decide) (by decide)).iff
        (((member M 2 0).and (three_adm M 6 (by decide))).some 2))).all 1)).all 0
  let f := fun i : Nat => if i = 4 then κ else S
  have mem i (_ : i < 6) : M.mem (f i) X := by unfold f; split <;> assumption
  have q : ProjectAt M X κ S U ↔ ProjectAt M Y (M.app j κ) (M.app j S) (M.app j U) :=
    elementary_transfer_parameters e test 6 f ux mem
  exact (project_iff (x.up e ty) (e.1.2 _ kx).1 (e.1.2 _ sx).1 (e.1.2 _ ux).1).mp
    (q.mp ((project_iff x kx sx ux).mpr v))

theorem under_swap (e : Elementary M X Y j) (x : FiniteCore M X) (ty : M.isTrans Y)
    (kx : M.mem κ X) (sx : M.mem S X) (ux : M.mem U X)
    (v : ∀ i b, M.mem i κ → M.mem b κ → (M.atPair U i b ↔ M.atPair S b i)) :
    ∀ i b, M.mem i (M.app j κ) → M.mem b (M.app j κ) →
      (M.atPair (M.app j U) i b ↔ M.atPair (M.app j S) b i) := by
  have test : Adm M (fun N s => SwapAt M N (s 4) (s 5) (s 6)) :=
    ((member M 0 4).imp (((member M 1 4).imp
      ((graphIn_adm_wide M 8 6 0 1 (by decide) (by decide) (by decide)).iff
        (graphIn_adm_wide M 8 5 1 0 (by decide) (by decide) (by decide)))).all 1)).all 0
  let f := fun i : Nat => if i = 4 then κ else S
  have mem i (_ : i < 6) : M.mem (f i) X := by unfold f; split <;> assumption
  have q : SwapAt M X κ S U ↔ SwapAt M Y (M.app j κ) (M.app j S) (M.app j U) :=
    elementary_transfer_parameters e test 6 f ux mem
  exact (swap_iff ty (e.1.2 _ kx).1 (e.1.2 _ sx).1 (e.1.2 _ ux).1).mp
    (q.mp ((swap_iff x.trans kx sx ux).mpr v))

end Derived
end IU13B1.Neeman
