import MartinLR.Transfer.GraphCell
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


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Book
variable {y a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {B : Catalogue w} (v : TLe (join w X) Y) (v' : TLe A₀ Y) (y' : C.o=IU823FO.bit Y)
variable (eq : C.g = lists B.rows X)



variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}

variable {k' c' x' t' l' u' s' r' : N M}
namespace Slots
variable {K' L' R'' F' G' W' P' H' T'' N' : Fn M}
open Register Register.Sequence
variable {m' n' q' : N M}
open CDF.Kernel
variable (key : Computes C.o (IU823FO.bit C.K))
variable {S' U'' : Fn M}

variable {T₀ T₁ : N M → Real M}

theorem projectionPC (v : Computes o (IU823FO.bit K)) (t : Computes o a) (r : Accessible o T₀) :
    Accessible o (fun i => projection K (a i) (T₀ i)) := by
  let d := decodePC t.left
  let w := Register.rowPC v (d.pre ident.left) ((widthPC t).ap ident.left) ident.right.left
  apply (Computes.ap r (ident.left.pair (w.pair ident.right.right))).cong
  intro j
  simp only [projection,Register.extract_bit K (regionD _),lo_cp,hi_cp]
  rfl

theorem cellPC (v : Computes o (IU823FO.bit K)) (t : Computes o a)
    (s : Computes o b) (k : Computes o f) (r : Accessible o T₀) (w : Accessible o T₁) :
    Check o (fun i => cell K (a i) (b i) (f i) (T₀ i) (T₁ i)) := by
  let x := projectionPC v t r
  let y := projectionPC v t w
  let n := widthPC t
  let h := dimensionPC t
  let j := Check.eq t.right.right.right.right.left (kon 0)
  let e := Check.eq (Register.packPC (n.add k) h x) (Register.packPC (n.add k) h y)
  let u := Mesh.meshPC h n (ratePC t s) x y k
  apply (Test.orPC (j.both e) (j.neg.both u)).congr
  intro i
  change (threshold (a i)=0 ∧ _ ∨ ¬threshold (a i)=0 ∧ _) ↔ _
  unfold cell
  by_cases h : threshold (a i)=0
  · simp only [h,true_and,not_true_eq_false,false_and,or_false,ite_true,plus_eq]
  simp only [h,false_and,not_false_eq_true,true_and,false_or,ite_false]

def test (K : Real M) (j : N M) (X Y : Real M) :=
  cell K (lo j) (lo (hi j)) (hi (hi j)) X Y

theorem cellD (v : Computes o (IU823FO.bit K)) {R S : Γ → Real M}
    (t : Num A I) (s : Num A H) (k : Num A U') (r : RV A R) (w : RV A S) :
    IU823FO.D A (fun i => cell K (I i) (H i) (U' i) (R i) (S i)) := by
  let p := ident.right.right.right (o:=o)
  let b := cellPC v ident.left ident.right.left ident.right.right.left
    (sampleAccess p.left) (sampleAccess p.right)
  let g := (FnV.fixed (radiusPC v ident.left ident.right).1).call (t.cp k)
  apply (b.localPred (t.cp (s.cp (k.cp ((cylD r g).cp (cylD w g)))))).congr
  intro i
  simp only [lo_cp,hi_cp]
  have e := agreeCyl (sample_mem (Cyl (R i) (radius K (I i) (U' i))))
  have h := agreeCyl (sample_mem (Cyl (S i) (radius K (I i) (U' i))))
  exact ⟨cell_local (fun n l => (e n l).symm) (fun n l => (h n l).symm),cell_local e h⟩

theorem mapsD (v : Computes o (IU823FO.bit K)) {R S : Γ → Real M}
    (t : Num A I) (s : Num A H) (r : RV A R) (w : RV A S) :
    IU823FO.D A (fun i => maps K (I i) (H i) (R i) (S i)) := by
  simp only [maps_iff]
  exact IU823FO.D.allN (cellD v t.up s.up (Num.norm (V.last A)) r.up w.up)

theorem valueD {R S : Γ → Real M} (t : Num A I) (r : RV A R) (w : RV A S) :
    Num A (fun i => value (I i) (R i) (S i)) :=
  t.hi.hi.hi.look ((cylD r t.hi.lo).cp (cylD w t.hi.lo))

theorem liveD (t : Num A I) : IU823FO.D A (fun i => live (I i)) :=
  (t.lo.eq (Num.const _)).neg
theorem touchesD (t : Num A I) (r : Num A H) :
    IU823FO.D A (fun i => touches (I i) (H i)) :=
  (liveD t).and (((r.lt t.hi.lo.lo).and ((t.hi.lo.hi.look r).eq (Num.const 1))).and
    (r.lt t.hi.hi.hi.lo))

end Slots
end Book
end Visits
end MartinLR.Transfer
