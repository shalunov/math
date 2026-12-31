import MartinLR.Transfer.NoRational

/-! The alternative output at a fixed random input has no convention
dependence. No randomness assumption on that alternative is made. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

namespace Mesh
variable {b m w a : N M} {F : Γ → Fn M} {W X : Γ → N M}

variable {R O Y Z : Real M}

theorem opposite (A : Steps M) (a : MartinLof O R)
    (u : Integral A.law R Y) (v : Integral A.law R Z) (d : A.depth≤n)
    (h : rank Y n<rank Z n) : False := by
  apply irrational (w:=sigma (rank Z n) (A.table n)) (n:=n) a A.total_pos
  intro k
  have y := (Steps.rank_span Y n k).2
  have z := (Steps.rank_span Z n k).1
  have p := ll y (mul_rle (Sle.mpr h) (pow k))
  have e : A.law.depth≤n+k := ll d (leP _ _)
  have b : Cell A.total (A.table (n+k)) (rank R (n+k)) (rank Y (n+k)) := u _ e
  have c : Cell A.total (A.table (n+k)) (rank R (n+k)) (rank Z (n+k)) := v _ e
  rw [←A.refine_sum d (le_of_lt (rank_bound Z n)) k,succ_add]
  exact ⟨ll b.2 (prefix_le (A.defined _) p),ll (prefix_le (A.defined _) z) c.1⟩

theorem no_tie (A : Steps M) (a : MartinLof O R)
    (u : Integral A.law R Y) (v : Integral A.law R Z) (h : Before Y Z) : False := by
  obtain ⟨j,w⟩ := rank_edge h
  refine opposite A a u v (leP A.depth j) ?_
  exact (total _ _).resolve_left fun m =>
    nlt (rank_before (leQ _ _) m) (w ▸ IU823FO.next _)

theorem unique_output (A : Steps M) (a : MartinLof O R)
    (u : Integral A.law R Y) (v : Integral A.law R Z) : Y=Z := by
  rcases split_before Y Z with p|p|p
  · exact p
  · exact (no_tie A a u v p).elim
  exact (no_tie A a v u p).elim

theorem unique_input (A : Steps M) (a : MartinLof O R)
    (u : Integral A.law R Y) (v : Integral A.law Z Y) : R=Z := by
  rcases split_before R Z with p|p|p
  · exact p
  · obtain ⟨i,z,g⟩ := late A.depth (left_gap p a)
    exact False.elim ((IU823FO.ir _) (CDF.step (A.defined _) A.total_pos
      (u i z) (v i z) (A.law.high i z _ (rank_bound _ _)) g))
  obtain ⟨i,z,g⟩ := late A.depth (right_gap p a)
  exact False.elim ((IU823FO.ir _) (CDF.step (A.defined _) A.total_pos
    (v i z) (u i z) (A.law.high i z _ (rank_bound _ _)) g))

def RandomRows (h : N M) (O R : Real M) := ∀ i, i<h → MartinLof O (lane i R)

theorem law_eq (t : Regular h n f) (v : i<h)
    (p : pack n Y i=pack n Z i) : rowLaw t Y v=rowLaw t Z v := by
  have w : node h n f Y i=node h n f Z i := by unfold node; rw [p]
  have same (a b : Steps M) (d : a.depth=b.depth) (w : a.w=b.w) : a=b := by
    cases a
    cases b
    cases d
    cases w
    rfl
  exact same _ _ rfl w

end Mesh
end Kernel
end CDF
end MartinLR.Transfer
