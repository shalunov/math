import IU13BMountDeriveDigits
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

theorem digits_adm (M : ZFCModel.{0}) : Adm M (fun N s => DigitsAt M N (s 8) (s 9) (s 10)) :=
  (((member M 0 8).imp
      (((member M 1 0).imp
      (((member M 2 0).imp
      (((member M 3 8).and
      ((graphIn_adm_wide M 12 9 3 1 (by decide) (by decide) (by decide)).and ((graphIn_adm_wide M 12 10 3 2 (by decide) (by decide) (by decide)).and
       (((member M 4 3).imp
      (((member M 5 0).and
      (((member M 6 0).and
      ((graphIn_adm_wide M 12 9 4 5 (by decide) (by decide) (by decide)).and ((graphIn_adm_wide M 12 10 4 6 (by decide) (by decide) (by decide)).and
       (((member M 7 3).imp
      ((graphIn_adm_wide M 12 9 7 5 (by decide) (by decide) (by decide)).imp ((graphIn_adm_wide M 12 10 7 6 (by decide) (by decide) (by decide)).imp (Emb.equal M 4 7)))).all 7)))).some 6)).some 5)).all 4)))).some 3)).all 2)).all 1)).all 0)

theorem under_digits (e : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (kx : M.mem κ X) (lx : M.mem l X) (rx : M.mem r X) (p : SmallDigits M κ l r) :
    SmallDigits M (M.app j κ) (M.app j l) (M.app j r) := by
  let f := fun i : Nat => if i = 8 then κ else l
  have mem i (_ : i < 10) : M.mem (f i) X := by unfold f; split <;> assumption
  have t : DigitsAt M X κ l r ↔ DigitsAt M Y (M.app j κ) (M.app j l) (M.app j r) :=
    elementary_transfer_parameters e (digits_adm M) 10 f rx mem
  exact (digits_iff ty (e.1.2 _ kx).1 (e.1.2 _ lx).1 (e.1.2 _ rx).1).mp
    (t.mp ((digits_iff tx kx lx rx).mpr p))

end Derived
end IU13B1.Neeman
