import RR.ModelAssembly
import RR.ModelExactProduct
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Assembly
universe u
variable {M : Model.{u}}
open Classical Listing Listing.Lottery
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {A : Moves M} (c : Coins A.m) (q : Op M)
variable {w l : N M} (b : Coins w)
variable {B : Bi M} {X : N M → N M → Real M}
variable {Z : Real M → Prop} {x : Real M}

/-- A genuine specialization of the random-tape step for child laws
depending on finite prefixes. No local dependence is claimed for the
pointwise least field. -/
theorem update_count (g : Grid (eight A.m) w) (d : BiD B) (z : Region M Z)
    (v : LawsD X) (e : ∀ i, i < eight A.m → ∀ y,
      B (A.T i x) y = X i (Grid.digit b y))
    (h : Grid.blockDepth c b (eight A.m) ≤ l) :
    size (fun y => Z (update A c q B x y)) l =
      times (g.totalHits (operators q) X A.m (five A.m) Z)
        (Grid.multiplicity c b (eight A.m) l) := by
  have eq (y) : update A c q B x y =
      Grid.tapeStep c b (operators q) X (eight A.m) (five A.m) y := by
    apply threshold_eq (sonsD A q d x y)
      (fun i => applyD q i (v i (Grid.digitD b (laneD i.s (RV.const y)))))
    intro i u
    rw [sons,operators,e i u]
  simp only [eq]
  exact g.tape_count c b (opD q) v z _ h

end RR.Internal.Assembly

