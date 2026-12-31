import MartinLR.Recovery.ProbeCheck
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift
variable {I J K : Γ → N M} {C : Γ → Real M}

open FirstJump.Coding.Internal (Later finite_later Binary)
variable {o R R' u' r' s' y' : Real M} {e g m : N M} {R₀ T Y : Γ → Real M}

open FirstJump
variable {β C₀ τ μ : Real M → Real M}

def HighCut (o : Real M) (e w i j : N M) :=
  High o e (lo (lo i)) (lo j) w (hi i) (lo (hi j)) (lo (hi (hi j))) (hi (hi (hi j)))

def Matching (z : Real M) (q : N M) :=
  Matches z (lo q) (table (lo (hi q)) (hi (hi q)))

theorem highCutPC (o : Real M) (e w i : N M) : Check (bit o) (HighCut o e w i) :=
  highPC o e (lo (lo i)) w (hi i) ident.left ident.right.left ident.right.right.left
    ident.right.right.right

theorem observation_name (o : Real M) (e w i : N M) :
    ∃ U, TLe U o ∧ UniformOpen o U ∧
      ∀ j y, OpenAt U j y ↔ HighCut o e w i j := by
  obtain ⟨U,b,p⟩ := check_real ((highCutPC o e w i).pre ident.left)
  refine ⟨U,b,⟨_,emitAllPC b,registers U⟩,fun j y => ?_⟩
  have v (u : N M) : Mark U j u ↔ HighCut o e w i j := by
    simpa only [Mark,lo_cp,hi_cp] using p (cp j u)
  exact ⟨fun ⟨u,h,_⟩ => (v u).mp h,fun t => ⟨_,(v _).mpr t,own y 0⟩⟩

theorem named_observations (p : NearFull (Success a β C₀ τ μ i x (join z b) o e) w) :
    ∃ U, TLe U o ∧ UniformOpen (join x o) U ∧
      (∀ j y, OpenAt U j y ↔ HighCut o e w i j) ∧
      ∀ n, ∃ q, Matching z q ∧ OpenAt U (cp n q) (join x o) := by
  obtain ⟨U,t,_,v⟩ := observation_name o e w i
  refine ⟨U,t,⟨_,emitAllPC (t.trans (join_r x o)),registers U⟩,v,fun n => ?_⟩
  obtain ⟨k,m,l,u,h⟩ := high_table p n
  refine ⟨cp k (cp m l),?_,(v _ _).mpr ?_⟩
  · simpa only [Matching,lo_cp,hi_cp] using correct_matches u
  simpa only [HighCut,lo_cp,hi_cp] using h

end Triangle
end MartinLR.Recovery
