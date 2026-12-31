import Directed.TwistFair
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

namespace Binary
open Predictor Tensor RR.Internal.Reading
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ c₁ c₂ : N M}
variable {P₁ P₂ : Track M} {D₀ : Real M → Prop} {Φ : Real M → Real M}
variable {τ : N M → Real M → N M} {S₀ : N M → Real M → Real M}
open PrefixGap
variable {g : Fn M}

def implements (f : Fn M) (r k j V : N M) :=
  ∀ i, i < k → ∀ x, program (S (lo (f j))) V i x = viewAt f j i (twist r x)

theorem implementsD (h : Inside f) (r k : N M) : SeqDef M (implements f r k) := by
  intro Γ A _ _ j v
  apply IU823FO.D.allN
  let i := Num.norm (V.last A)
  let a := ((FnV.fixed h).call j).lo.s
  apply IU823FO.D.imp (i.lt (Num.const _))
  apply allR
  let x := RV.view (V.last A.up)
  exact (v.up.up.look (i.up.cp (cylD x a.up.up))).eq (viewD h j.up.up i.up (twistD r x))

theorem implements_exists (h : Inside f) (r k j : N M) :
    ∃ V, implements f r k j V := by
  let m := S (lo (f j))
  let g := fun z => viewAt f j (lo z) (twist r (sample (hi z)))
  let i := Num.norm (V.root M)
  have a : Inside g :=
    graph_exists (viewD h (Num.const j) i.lo (twistD r (sampleD i.hi)))
  refine ⟨tab (S (cp k (lastWord m))) g,fun t b x => ?_⟩
  have l : cp t (Cyl x m) < S (cp k (lastWord m)) :=
    ltS.mpr (cpMono (le_of_lt b) (level_le _ _ ⟨_,rfl⟩))
  change look _ (cp t (Cyl x m)) = _
  rw [look_tab a l]
  simp only [g,lo_cp,hi_cp]
  exact (view_agree (f:=f) (n:=j) (twist_next r (agreeCyl (sample_mem _))) _).symm

def turn (f : Fn M) (r k : N M) (j : N M) :=
  cp (S (lo (f j))) (minim (implements f r k j))

theorem turn_in (h : Inside f) (r k : N M) : Inside (turn f r k) := by
  let i := Num.norm (V.root M)
  exact graph_exists (((FnV.fixed h).call i).lo.s.cp
    (minD (P:=fun z => implements f r k (asN M z))
      (implementsD h r k i.up (Num.norm (V.last _)))))

theorem turn_span (f : Fn M) (r k j : N M) : span (turn f r k) j = S (span f j) := by
  rw [span,turn,lo_cp,ps];rfl

theorem turn_view (h : Inside f) (l : i < k) (r j : N M) (X : Real M) :
    viewAt (turn f r k) j i X = viewAt f j i (twist r X) := by
  rw [viewAt,turn,lo_cp,hi_cp]
  exact (min_spec (SeqDef.row (implementsD h r k) j) (implements_exists h r k j)).1 i l X

theorem turn_fits (h : Inside f) (u : Predictor.Fits f k S₀) (r : N M) :
    Predictor.Fits (turn f r k) k (fun i x => S₀ i (twist r x)) := by
  intro j
  exact (twist_thin r (u j)).sub fun x w g => w (fun i l => (turn_view h l r j x).trans (g i l))

end Binary

end Directed
