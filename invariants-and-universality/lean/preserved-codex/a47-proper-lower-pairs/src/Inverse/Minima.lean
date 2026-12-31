import Inverse.Fresh
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {G₀ D₀ H : M.obj} {J L : Real M → M.obj} {E : Real M}

theorem no_fresh_failure (ad : AD M) (Q : Real M) : ¬freshFailure Q := by
  rintro ⟨B,G,k,_,g,t⟩
  apply t
  apply (fresh_recovery ad B G g k).sub
  rintro z ⟨V,W,x,y,e,c,n⟩ s
  exact n (s _ _ x y e c)

/-- Actual upper recovery at every cut of the high vertex. No randomness
or genericity condition is imposed on the particular label name X. -/
def readsUpper (J : Real M → M.obj) (Y : Real M) :=
  ∀ X T Q C, J Y = degree X → degree (join Y X) = degree T →
    genericCut Q Y C → Least C T Y

theorem actual_minimum (ad : AD M) (f : MapsDegrees M H) (v : doubleBound L)
    (h : translated (pull M H) P) : OnCone (readsUpper (composed M H L)) := by
  obtain ⟨b,r⟩ := printed_roots ad f v h
  obtain ⟨c,w⟩ := weak_upper_cone ad f v h
  refine ⟨join b (join c P),fun Y y X T Q C e t o => ?_⟩
  have l := (join_r _ _).trans y
  have z := (join_r _ _).trans l
  obtain ⟨U,a,g⟩ := r Y ((join_l _ _).trans y)
  have m : inFiber (composed M H L) P (join P U) T Y :=
    ⟨z,g,(join_eq_degree (rfl : degree Y = _) (g.symm.trans e)).trans t⟩
  have u := rootBase z ⟨U,a,g⟩ m (TLe.refl _)
  exact (least_or_fresh (w _ ((join_l _ _).trans l)) (TLe.refl P) m u o).resolve_right
    (no_fresh_failure ad Q)

/-- A reusable receiver for arbitrary, independently constructed inverse
edges with exactly the displayed label and upper. -/
theorem recover_pair (m : readsUpper J Y) (n : readsUpper J Z)
    (p : inFiber J B X T Y) (q : inFiber J B W T Z)
    (c : genericCut Q Y C) (e : genericCut Q Z E)
    (t : degree (join C E) = degree T) :
    ∃ U V, decoder C E = some (U,V) ∧ degree U = degree Y ∧ degree V = degree Z := by
  apply decoder_spec.mp
  exact ⟨m X _ Q C p.2.1 (p.2.2.trans t.symm) c,n W _ Q E q.2.1 (q.2.2.trans t.symm) e⟩

/-- Countably many positions, stronger K rows, common further meets,
and exact cross-row decoding in the inverse fibre at all high uppers.
This assertion concerns degrees, without the directed record spectrum. -/
theorem inverse_rectangles (ad : AD M) (f : MapsDegrees M H) (g : DegreeMap L)
    (v : doubleBound L) (h : translated (pull M H) P) (Q : Real M) :
    rectangles (composed M H L) P Q :=
  (rectangle_or_fresh ad f g v h Q).resolve_right (no_fresh_failure ad Q)

theorem rectangle.decode (d : rectangle J B P R T X Z G₀ H) (i j s t : N M) :
    let C := memberAt (entry M H i) s
    let E := memberAt (entry M H j) t
    (i = j → decoder C E = none) ∧
    (i ≠ j → degree (join C E) = degree T ∧
      ∃ U V, decoder C E = some (U,V) ∧ degree U = degree (entry M G₀ i) ∧
        degree V = degree (entry M G₀ j)) := by
  dsimp only
  constructor
  · rintro rfl
    exact (d.2.1 i).none s t
  intro e
  exact ⟨(lower_pair d.1 d.2.1 e s t).1,d.2.2.1 i j s t e⟩

end Inverse
