import MartinLR.Recovery.GridWeights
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

def depth (k : N M) := ev (ev k)

/-- The array and query tape are interleaved. Within the array the
hidden tape is the odd half, so depth 4k reads exactly k hidden bits. -/
def bucket (k i : N M) :=
  address k (oddPart (evenPart (sample (word (depth k) i))))

theorem depthD (k : Num A I) : Num A (fun z => depth (I z)) :=
  (k.add k).add (k.add k)

theorem bucketD (k : Num A I) (i : Num A J) :
    Num A (fun z => bucket (I z) (J z)) :=
  addressD k (oddD (evenD (sampleD ((wordsD (depthD k)).look i))))

theorem bucket_in (k : N M) : Inside (bucket k) :=
  graph_exists (bucketD (Num.const _) (Num.norm (V.root M)))

theorem bucket_eq (k : N M) (x h t : Real M) :
    bucket k (address (depth k) (join (join x h) t)) = address k h := by
  let z := join (join x h) t
  have p := (FirstJump.Coding.Internal.slot_spec
    (show Level (depth k) (Cyl z (depth k)) from ⟨_,rfl⟩)).2
  have a := (split_agree (split_agree (agreeCyl (sample_mem (Cyl z (depth k))))).1).2
  unfold z at a
  rw [even_join,odd_join] at a
  unfold bucket
  unfold address
  unfold z at p
  rw [p]
  exact congrArg (FirstJump.Coding.Internal.slot k) (cyl_eq a).symm

def subtotal (H : N M → Real M → N M → Fn M) (d m k j : N M) :=
  accum (weighted (weights H d m (depth k)) (bucket k) j) (pow (depth k))

theorem subtotalD (a : GridDef H) (d : Num A I) (m : Num A J) (k : Num A K) (j : Num A L) :
    Num A (fun z => subtotal H (I z) (J z) (K z) (L z)) := by
  apply sumD (F:=fun z => weighted (weights H (I z) (J z) (depth (K z)))
    (bucket (K z)) (L z)) (powerD (depthD k))
  let i := Num.norm (V.last A)
  exact Num.cond ((bucketD k.up i).eq j.up) (weightD a d.up m.up (depthD k.up) i)
    (Num.const _)

def denom (H : N M → Real M → N M → Fn M) (d k : N M) :=
  plus (plus (plus k (ev k)) (depth k)) (width (strong H) d)

theorem units (H : N M → Real M → N M → Fn M) (d k : N M) :
    stretch (pow k) (denom H d k) =
      stretch (mass (depth k)) (width (strong H) d) := by
  have e : plus k (plus k (ev k)) = depth k := (add_assoc ..).symm
  rw [denom,stretch_assoc,stretch_assoc,pow,←stretch_assoc 1 k _,e]
  rfl

def Large (H : N M → Real M → N M → Fn M) (d m k : N M) :=
  Over (subtotal H d m k) k (denom H d k) d

theorem largeD (a : GridDef H) (d : Num A I) (m : Num A J) (k : Num A K) (x : RV A X) :
    D A (fun z => Large H (I z) (J z) (K z) (X z)) := by
  let w := ((FnV.fixed (strong_clock a).inside).call d).hi.lo
  exact (powerD (((k.add (k.add k)).add (depthD k)).add w)).lt
    (stretchD (subtotalD a d m k (addressD k x)) d)

theorem large_price (a : Majorant H) (d m : N M) :
    Later fun k => Thin (Large H d m k) (S (S (S (ev d)))) := by
  obtain ⟨u,h⟩ := depth_budget a d m
  refine ⟨u,fun k e => ?_⟩
  apply fiber_bound (weights_in a.internal _ _ _) (bucket_in k)
  rw [weight_sum a.internal,units,ps,ps,ps]
  exact h _ (ll e (ll (leP ..) (leP ..)))
end MartinLR.Recovery.Hidden
