import IU13BMountWitnessHolds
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
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace Calculus
open HullCode
variable {f h b c d t' I' T' : M.obj}

open HullCode.Book

/-- The actual marked shell, with agreement on every internally represented
fiber, is enumerated in P from exactly the chosen support ordinal. -/
theorem shell_size (p : Local M P) (l : Bounds M P) (ap : M.mem A P) (bp : M.mem B P)
    (x : Stocked M X) (rc : RegularCut M X α H B) (wa : M.mem M.omega α)
    (ba : M.sub B A) (aa : M.mem α A) (fa : M.mem F A)
    (ep : M.mem e P) (m : M.Map e α B) (o : M.Onto e α B)
    (u : Agreement M P A C J) (cart : M.Product M.omega A W)
    (k : M.Rel (M.power W) A R (SkOp M A C M.omega))
    (shell : Shell M A (M.adjoin (M.adjoin B α) F) R U) :
    M.mem U P ∧ ∃ f, M.mem f P ∧ M.Map f α U ∧ M.Onto f α U := by
  obtain ⟨I,r⟩ := truth_codes p l ap bp x rc wa
  have f := (rc.relative_local x.toLocal wa).toFiniteCore
  obtain ⟨K,kp,g,a⟩ := witness_table p l ap bp r u f ba aa fa
  have mark := shell.closed.1 F ((M.adjoin_iff _ _ _).mpr (.inr rfl))
  exact HullCode.size p l bp ap kp g x rc wa (a.stable r p ap u cart k shell.closed)
    (fun L sub st => shell.least L sub (a.holds r p ap cart k sub st)) mark (p.trans _ ap _ aa) ep m o
end Calculus
end IU13B1.Neeman
