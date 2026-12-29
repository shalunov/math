import RR.ModelDrawMass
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

variable {w l r t : N M}
namespace Grid
variable (g : Grid n w) (c : Coins m) (b' : Coins w)

variable {X Y : N M → N M → Real M} {Z : Real M → Prop}
variable {F : N M → Real M → Real M}

def tapeStep (F : N M → Real M → Real M) (X : N M → N M → Real M)
    (n t : N M) (y : Real M) :=
  threshold n t (c.draw y) (fun i => F i (X i (digit b' (lane (S i) y))))

theorem tape_eq (d : FamilyD M F) (x : LawsD X)
    (h : g.readsSeeds c b' s j y) (t : N M) :
    tapeStep c b' F X n t y = g.result F X t s j := by
  unfold tapeStep result
  rw [h.1]
  apply threshold_eq _ (LawsD.row (g.obsD d x) s)
  · intro i v
    rw [h.2 i v,observations]
  exact fun i => d i (x i (digitD b' (laneD i.s (RV.const y))))

theorem tape_event (d : FamilyD M F) (x : LawsD X) (t : N M) (Z : Real M → Prop) :
    (fun y => Z (tapeStep c b' F X n t y)) = g.cylinders c b' (g.success F X t Z) := by
  funext y
  apply propext
  constructor
  · intro r
    obtain ⟨s,j,u,v,h⟩ := g.read_exists c b' y
    rw [g.tape_eq c b' d x h] at r
    exact ⟨s,j,u,v,r,h⟩
  rintro ⟨s,j,_,_,r,h⟩
  rw [g.tape_eq c b' d x h]
  exact r

theorem tape_count (d : FamilyD M F) (x : LawsD X) (p : Region M Z)
    (t : N M) (h : blockDepth c b' n ≤ l) :
    size (fun y => Z (tapeStep c b' F X n t y)) l =
      times (g.totalHits F X m t Z) (multiplicity c b' n l) := by
  rw [g.tape_event c b' d x]
  exact g.cylinder_size c b' (P:=g.success F X t Z) h
    (area_card (g.successD d x p t) (volume w n) m)

theorem scaled_mono {k l : N M} (h : k ≤ l) (u : N M) : times k u ≤ times l u := by
  obtain ⟨r,rfl⟩ := apart h
  rw [add_times]
  exact leP _ _

theorem chain (u v w : N M) : times u (times v w) = times (times u v) w := by
  apply D.ind (r:=fun i => times i (times v w) = times (times i v) w) _ _ _ u
  · let i := Num.norm (V.root M)
    exact (timesD i (Num.const _)).eq (timesD (timesD i (Num.const _)) (Num.const _))
  · rw [times0,times0,times0]
  intro i ih
  rw [timesS,timesS,add_times,ih]

/-- The finite-law discrepancy for a SINGLE actual tape. For child
laws encoded by width-d samples, the normalized right-hand error is
the sum of child errors divided by the number of thresholds. -/
theorem tape_discrepancy (d : FamilyD M F) (f : Increasing F)
    (p : Region M Z) (z : Inc Z) (x : LawsD X) (y : LawsD Y) (v : Inside a)
    (q : ∀ i, i < n → Diff w (a i) (X i) (Y i)) (t : N M) (h : blockDepth c b' n ≤ l) :
    times w (size (fun r => Z (tapeStep c b' F X n t r)) l) ≤
      plus (times w (size (fun r => Z (tapeStep c b' F Y n t r)) l))
        (times (times (volume w n) (sigma n a)) (multiplicity c b' n l)) := by
  obtain ⟨g⟩ := has_grid n w
  rw [g.tape_count c b' d x p _ h,g.tape_count c b' d y p _ h,chain,chain w,
    ←add_times]
  exact scaled_mono (g.product_discrepancy d f p z x y v q _ _) _

end Grid

end Lottery

end Listing
end RR.Internal
