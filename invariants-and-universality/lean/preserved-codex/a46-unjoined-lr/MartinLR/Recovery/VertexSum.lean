import MartinLR.Recovery.Simultaneous
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Rounding FirstJump.Coding.Internal
open FirstJump.Majorants.Internal.L2 (list)
open Listing.Lottery.Shift.Energy (ind ind_mass indM point measured_in)
variable {f g : Fn M} {a e d l p q u v N₀ B : N M}
variable {L Q₀ : Γ → N M}
open Signed
variable {H : N M → Real M → N M → Fn M} {m₀ : N M}

/-- Sum the first m nonnegative majorant levels at one point. -/
def pileAt (H : N M → Real M → N M → Fn M) (y : Real M) (m q j : N M) :=
  accum (fun n => H n y q j) m

theorem pileAtD (a : GridDef H) (y : RV A Y) (m : Num A I) (q : Num A J) (j : Num A K) :
    Num A (fun z => pileAt H (Y z) (I z) (J z) (K z)) :=
  sumD (F:=fun z n => H n (Y z) (J z) (K z)) m
    ((a (Num.norm (V.last A)) y.up q.up).call j.up)

theorem pile_in (a : GridDef H) (y : Real M) (m q : N M) : Inside (pileAt H y m q) :=
  graph_exists (pileAtD a (RV.const _) (Num.const _) (Num.const _) (Num.norm (V.root M)))

theorem vertex_mass (a : Majorant H) (y : Real M) (m : N M) :
    Later fun q => accum (pileAt H y m q) (pow q) ≤ ev (mass q) := by
  have u : Later (fun q => ∀ n, n < m → stretch (accum (H n y q) (pow q)) n ≤ mass q) := by
    apply finite_later (P:=fun n q => stretch (accum (H n y q) (pow q)) n ≤ mass q)
    · exact fun n q => (stretchD (sumD (powerD q) (a.internal n (RV.const _) q)) n).le (massD q)
    exact fun n _ => a.mean n y
  apply u.map
  intro q b
  have t : Matrix M (fun n => H n y q) := fun n j => (a.internal n (RV.const _) (Num.const _)).call j
  change accum (fun j => accum (fun n => H n y q j) m) (pow q) ≤ _
  rw [←exchange t]
  have h := geom_finite (b:=0) (partial_in t (pow q)) (m:=m) (B:=mass q)
    (fun i l => by rw [zp]; exact b i l)
  rwa [stretch_zero] at h

def byHidden (H : N M → Real M → N M → Fn M) (y : Real M) (m k j : N M) :=
  accum (weighted (pileAt H y m (depth k)) (bucket k) j) (pow (depth k))

theorem byHiddenD (a : GridDef H) (y : RV A Y) (m : Num A I) (k : Num A J) (j : Num A K) :
    Num A (fun z => byHidden H (Y z) (I z) (J z) (K z)) := by
  apply sumD (F:=fun z => weighted (pileAt H (Y z) (I z) (depth (J z)))
    (bucket (J z)) (K z)) (powerD (depthD k))
  let i := Num.norm (V.last A)
  exact Num.cond ((bucketD k.up i).eq j.up) (pileAtD a y.up m.up (depthD k.up) i)
    (Num.const _)

theorem byHidden_mono (a : GridDef H) (y : Real M) (q j : N M) (t : i ≤ k) :
    byHidden H y i q j ≤ byHidden H y k q j := by
  have u (m) := row_in (weightedD (pile_in a y m (depth q)) (bucket_in q)) j
  apply sum_le (u i) (u k)
  intro l _
  unfold weighted
  split
  · apply accum_grows _ t
    exact graph_exists ((a (Num.norm (V.root M)) (RV.const _) (Num.const _)).call (Num.const _))
  exact refl _
end MartinLR.Recovery.Hidden
