import Directed.PosteriorCauchy
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {D₀ E R₀ S₀ : Real M → Prop} {L r : N M}
variable {R : N M → N M → Real M → Prop} {P₀ : N M → Prop} {Q₀ : N M → N M → Prop}
variable {G₀ : Real M → Real M} {g₀ : Fn M} {U₀ : N M → N M → Real M → Prop}
variable {T : N M → Real M → Real M}

def Tight (f : Fn M) (k : N M) (T : N M → Real M → Real M) :=
  ∀ n, Thin (fun x => ¬∀ i, i < k → viewAt f n i x = Cyl (T i x) n) (S (S n))

theorem Tight.fits (t : Tight f k T) : Fits f k T := fun n =>
  cheaper (t n) (le_of_lt (next _))

def strictTable (T : N M → Real M → Real M) (k n z : N M) :=
  Thin (wrong T k n z) (S (S n))

theorem strictTableD (g : FamilyD M T) (k : N M) : SeqDef M (strictTable T k) :=
  fun n z => coverD n.s.s (wrongD g k n.up.up z.up.up (RV.view (V.last _)))

theorem tight_exists (ad : AD M) (g : FamilyD M T) (k : N M) :
    ∃ f, Inside f ∧ Tight f k T := by
  let f := fun n => minim (strictTable T k n)
  have h : Inside f := graph_exists (minD (P:=fun x => strictTable T k (asN M x))
    (strictTableD g k (Num.norm (V.root M)).up (Num.norm (V.last _))))
  refine ⟨f,h,fun n => ?_⟩
  have y : ∃ z, strictTable T k n z := by
    let L := fun i w x => w = Cyl (T i x) n
    have p : Requests M L := fun i w x => w.eq (cylD (g i x) (Num.const n))
    obtain ⟨U,m,Z,s,t⟩ := finite_table ad p (S (S n)) k (fun _ _ _ => ⟨_,rfl⟩)
    refine ⟨cp m Z,s.sub ?_⟩
    intro x r
    apply Classical.byContradiction
    intro v
    exact r (fun i a => by rw [lo_cp,hi_cp]; exact t x v i a)
  exact (min_spec (SeqDef.row (strictTableD g k) n) y).1

def Gate (D : Real M → Prop) (f : Fn M) (E : N M → Real M → Prop) :=
  Inside f ∧ ChoiceDef M E ∧ (∀ j, Local (f j) (E j)) ∧
    ∀ j, approx D (E j) (S (S j))

def accepts (z : N M) (x : Real M) := assigned (lo z) (hi z) 0 x

theorem acceptsD : ChoiceDef M accepts := fun z x =>
  (z.hi.look ((Num.const 0).cp (cylD x z.lo))).eq (Num.const _)

end Predictor

end Directed
