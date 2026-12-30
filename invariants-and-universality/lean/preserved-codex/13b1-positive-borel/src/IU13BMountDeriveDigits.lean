import IU13BMountDeriveLabel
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

def DigitsAt (M : ZFCModel.{0}) (X κ l r : M.obj) : Prop :=
  ∀ m, M.mem m X → M.mem m κ → ∀ a, M.mem a X → M.mem a m →
    ∀ b, M.mem b X → M.mem b m →
    ∃ d, M.mem d X ∧ M.mem d κ ∧ graphIn M X l d a ∧ graphIn M X r d b ∧
      ∀ t, M.mem t X → M.mem t d →
        ∃ x, M.mem x X ∧ M.mem x m ∧ ∃ y, M.mem y X ∧ M.mem y m ∧
          graphIn M X l t x ∧ graphIn M X r t y ∧
          ∀ u, M.mem u X → M.mem u d → graphIn M X l u x → graphIn M X r u y → t = u

theorem digits_iff (tx : M.isTrans X) (kx : M.mem κ X) (lx : M.mem l X) (rx : M.mem r X) :
    DigitsAt M X κ l r ↔ SmallDigits M κ l r := by
  constructor
  · intro p m mk a am b bm
    have mx := tx _ kx _ mk
    have ax := tx _ mx _ am
    have bx := tx _ mx _ bm
    obtain ⟨d,dx,dk,la,rb,q⟩ := p _ mx mk _ ax am _ bx bm
    refine ⟨_,dk,(graphIn_iff tx lx dx ax).mp la,(graphIn_iff tx rx dx bx).mp rb,?_⟩
    intro t td
    have ti := tx _ dx _ td
    obtain ⟨x,xi,xm,y,yi,ym,xt,yt,inv⟩ := q _ ti td
    refine ⟨_,xm,_,ym,(graphIn_iff tx lx ti xi).mp xt,(graphIn_iff tx rx ti yi).mp yt,?_⟩
    intro u ud ux uy
    have ui := tx _ dx _ ud
    exact inv _ ui ud ((graphIn_iff tx lx ui xi).mpr ux) ((graphIn_iff tx rx ui yi).mpr uy)
  intro p m mx mk a ax am b bx bm
  obtain ⟨d,dk,la,rb,q⟩ := p _ mk _ am _ bm
  have dx := tx _ kx _ dk
  refine ⟨_,dx,dk,(graphIn_iff tx lx dx ax).mpr la,(graphIn_iff tx rx dx bx).mpr rb,?_⟩
  intro t ti td
  obtain ⟨x,xm,y,ym,xt,yt,inv⟩ := q _ td
  have xi := tx _ mx _ xm
  have yi := tx _ mx _ ym
  refine ⟨_,xi,xm,_,yi,ym,(graphIn_iff tx lx ti xi).mpr xt,(graphIn_iff tx rx ti yi).mpr yt,?_⟩
  intro u ui ud ux uy
  exact inv _ ud ((graphIn_iff tx lx ui xi).mp ux) ((graphIn_iff tx rx ui yi).mp uy)

end Derived
end IU13B1.Neeman
