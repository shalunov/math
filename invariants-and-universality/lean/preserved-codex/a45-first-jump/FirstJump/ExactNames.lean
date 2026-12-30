import FirstJump.SignedNames

/-! Signed rational approximations including the zero endpoint. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal.Rounding (times_zero)
open FirstJump.Transfer.Internal (leftCE_iff_rational)
noncomputable section
namespace FirstJump.ExactNames
universe u
variable {M : Model.{u}}

/-- At stage s the value is (a(s) − d(s)) / b(s). In addition to
the nonnegative cuts, require some value strictly above each −2⁻ⁱ.
This excludes convergence to a negative scalar when m represents zero. -/
def Name (m : Real M) (a d b : Fn M) :=
  SignedNames.SignedName m a d b ∧
    ∀ i, ∃ s, stretch (d s) i < plus (stretch (a s) i) (b s)

def LeftCE (x m : Real M) :=
  ∃ a d b, Computes (bit x) a ∧ Computes (bit x) d ∧ Computes (bit x) b ∧
    Name m a d b

theorem iff {x m : Real M} : Internal.LeftCE x m ↔ LeftCE x m := by
  constructor
  · intro l
    obtain ⟨a,b,u,v,p,g,h⟩ := leftCE_iff_rational.mp l
    refine ⟨a,fun _ => 0,b,u,Computes.kon 0,v,⟨p,?_,?_⟩,?_⟩
    · simpa only [times_zero,p0] using g
    · simpa only [zero_stretch,p0] using h
    intro i
    refine ⟨0,?_⟩
    rw [zero_stretch]
    exact tll (p 0) (leQ _ _)
  rintro ⟨a,d,b,u,v,w,h,_⟩
  exact SignedNames.signed_iff.mpr ⟨a,d,b,u,v,w,h⟩

end FirstJump.ExactNames
