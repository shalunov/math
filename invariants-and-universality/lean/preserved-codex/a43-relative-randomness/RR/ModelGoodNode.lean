import RR.ModelHybrid
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery

open Path
variable {w t : N M} {X Y : N M → N M → Real M}
variable {T U V : N M → Real M → Real M} {G : Real M → Prop} {g : Real M → Real M}

def operators (p : Op M) (i : N M) (x : Real M) := applyAt p i x

theorem opD (p : Op M) : FamilyD M (operators p) := fun i x => applyD p i x

theorem op_inc (p : Op M) : Increasing (operators p) := by
  intro i x y h k
  rw [operators,operators,apply_bit,apply_bit]
  exact mono p h

def Few (G : Real M → Prop) (T : N M → Real M → Real M) (m : N M) :=
  ∀ x, G x → tally (misses G T x) (eight m) ≤ m

def ReadsBack (G : Real M → Prop) (g : Real M → Real M)
    (T : N M → Real M → Real M) (m : N M) (p : Op M) :=
  ∀ i, i < eight m → ∀ x, G x → G (T i x) →
    applyAt p i (visible g (T i x)) = visible g x

def ExactNode (G : Real M → Prop) (g : Real M → Real M)
    (T : N M → Real M → Real M) (m : N M) (p : Op M) :=
  ∀ x, G x → ∀ L : N M → Real M, RowsD L →
    (∀ i, i < eight m → G (T i x) → L i = visible g (T i x)) →
    ∀ j, j < m →
      threshold (eight m) (five m) j (fun i => applyAt p i (L i)) = visible g x

theorem exact_node (d : FamilyD M T) (a : Region M G)
    (b : Few G T m) {p : Op M} (r : ReadsBack G g T m p) : ExactNode G g T m p := by
  intro x q L l c j t
  apply threshold_exact (fun i => applyD p i (l i))
    (B:=misses G T x) (fun i => (a (d i (RV.const x))).neg) (b x q) t
  intro i y u
  have h := not_not.mp u
  rw [c i y h,r _ y x q h]

theorem grid_good (B : Grid (eight m) w) {p : Op M}
    (a : ExactNode G g T m p) (v : G x) (d : LawsD X)
    (h : ∀ i, i < eight m → G (T i x) → ∀ l, l < w → X i l = visible g (T i x))
    (u : s < volume w (eight m)) (r : j < m) :
    B.result (operators p) X (five m) s j = visible g x :=
  a x v (fun i => X i (B.get s i)) (fun i => d i (B.getD (Num.const s) i))
    (fun i l e => h i l e _ (B.good u l)) j r

theorem grid_error (B : Grid (eight m) w) (p : Op M) {Z : Real M → Prop}
    (u : Region M Z) (z : Inc Z) (d : LawsD X) (e : LawsD Y) (v : Inside a)
    (q : ∀ i, i < eight m → Diff w (a i) (X i) (Y i)) :
    times w (B.totalHits (operators p) X m (five m) Z) ≤
      plus (times w (B.totalHits (operators p) Y m (five m) Z))
        (times (volume w (eight m)) (sigma (eight m) a)) :=
  B.product_discrepancy (opD p) (op_inc p) u z d e v q _ _

end Lottery

end Listing
end RR.Internal
