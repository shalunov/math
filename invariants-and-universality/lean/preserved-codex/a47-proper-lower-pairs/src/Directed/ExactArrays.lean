import Directed.ExactDiagonal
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

namespace Resolution
open Design Product
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
  {I D₀ : M.obj} {O : Real M} {d : Design M}
set_option maxHeartbeats 1900000
set_option maxRecDepth 4100

/-- The choices of rows precede all four indices in pair recovery.
The last conjunct recovers the actual oriented record. -/
def rows (J : Real M → M.obj) (P C Q O R Z : Real M)
    (I D₀ : M.obj) (n : N M) :=
  let d := design M
  ∀ i, i < n → ∃ G₀ E₀, d.Placed I R Z i G₀ ∧ Attached Q O I D₀ i G₀ E₀ ∧
    (∀ t, ProperRow Q (d.retained I R Z i t) (entry M E₀ (d.retainedPos I R Z i t))) ∧
    (∀ k l s t, degree (d.retained I R Z i k) ≠ degree (d.retained I R Z i l) →
      let X := memberAt (entry M E₀ (d.retainedPos I R Z i k)) s
      let Y := memberAt (entry M E₀ (d.retainedPos I R Z i l)) t
      degree (join X Y) = degree O ∧
      ∃ U V, decoder X Y = some (U,V) ∧ degree U = degree (d.retained I R Z i k) ∧
        degree V = degree (d.retained I R Z i l)) ∧
    d.Recovered J P C R Z I E₀ i

/-- One probability for the entire array. The lists at i are the
saved vertices at sides zero and one. The retained enumeration
contains both, at cp 0 k and cp 1 k. -/
def rectangleAt (J : Real M → M.obj) (F : Obs M) (μ : Real M → Real M → Real M)
    (w₀ : Fn M) (P C B Q R O : Real M) (j : N M) :=
  let d := design M
  ∃ n I D₀ Z, ∃ ρ : Mixture M, 0 < n ∧ n ≤ w₀ j ∧ ρ.width = n ∧
    ρ.atLeast (fun _ => True) 1 ∧
    (∀ i, i < n → ∀ k, inFiber J B (join P R) O (d.retained I R Z i k)) ∧
    (∀ i, i < n → ∀ j, j < n → ∀ s t k l,
      degree (d.saved I R Z i s k) = degree (d.saved I R Z j t l) → i = j ∧ s = t ∧ k = l) ∧
    CoversAt (μ R) j (arrayClass F (d.retained I R Z) n) ∧
    (∀ i, i < n → ∀ k l, Same (F (d.retained I R Z i k)) (F (d.retained I R Z i l))) ∧
    (∀ i, i < n → ∀ k, ρ.overlap (d.persistent J P C (d.retained I R Z i k)) (w₀ j)) ∧
    (∀ i, i < n → ∀ k l, d.Reads J P C I R Z i k l ∧
      d.Exact J P C (d.saved I R Z i 0 k) (d.saved I R Z i 1 l)) ∧
    rows J P C Q O R Z I D₀ n

theorem exact_array (ad : AD M) (g : DegreeMap J) (h : High J P C)
    (p : TLe C B) (r : MartinLof P R)
    (low : ∀ X, TLe B X → ∃ U V, lowerPlan J Q X U V)
    (b : goodUpper J F μ w₀ P B Q j R O) :
    rectangleAt J F μ w₀ P C B Q R O j := by
  obtain ⟨T,n,I,D₀,Z,c,e,v⟩ := b
  have clear : ¬ (design M).Trouble P I R Z n := by
    rintro ⟨i,a,k,l,y⟩
    exact (v i a).2 k l y
  obtain ⟨_,ρ,y,_,⟨_,dis,cover,st,overlap,alt⟩,vertices,lst⟩ :=
    resolve_position (d:=design M) ad g h p r low
      (fun X _ _ l => (actual_channel ad l.1 X).1) c e (fun i a => (v i a).1)
  refine ⟨n,I,D₀,Z,ρ,c.1,c.2.1,y,ρ.probability,vertices,dis,cover,st,overlap,
    alt.resolve_left clear,?_⟩
  intro i a
  obtain ⟨G₀,E₀,u,x,s,t,z⟩ := lst i a
  exact ⟨G₀,E₀,u,x,s,t,z clear⟩

end Resolution

end Directed
