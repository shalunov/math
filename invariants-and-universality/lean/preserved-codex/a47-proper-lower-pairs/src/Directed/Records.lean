import Directed.Channel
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


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

open LeastPredecessor.Internal

open _root_.Edge FirstJump.Minima.Internal

open Design
variable {O : Real M}

/-- At an actual root the two sides have the prescribed meet,
simultaneously at every pair of indices. No contraction hypothesis is
used for this statement. -/
theorem meets (ad : AD M) (u : DegreeMap J) (d : High J P C)
    (p : TLe C B) (q : Root J P B R) (w : StableLabel J B)
    (a : Implementation g D₀) :
    AE (fun Z => ∀ i j, let s := D₀.seed B R Z
      Inverse.glb (leftAt s i) (D₀.rightAt s j) B) := by
  have t := (a.channel ad q.1 B).2.labels ad u w (TLe.refl _) w
  apply (a.random.both t).mono
  rintro Z ⟨b,l⟩ i j
  exact actual_meet ad d p q a.code a.random (a.encoded q.1) b i j (l i).1

def RecordsAt (D₀ : Design M) (J : Real M → M.obj) (P C B O R Z : Real M) :=
  let s := D₀.seed B R Z
  ∀ i j, let X := leftAt s i
         let W := D₀.rightAt s j
         let X' := join O X
         let W' := join O W
         let z := D₀.outputs B R i j Z
         Edge J C (join P R) X W ∧ Edge J C (join P R) X' W' ∧
         Inverse.glb X W B ∧ D₀.Original J P C s i j ∧
         D₀.decode J P C X W = some z ∧ D₀.decode J P C X' W' = some z

/-- All original and raised reads, or the independent-input obstruction
of the Edge receiver. O may include the fresh parameter. Its label is
held fixed before sampling the chart. -/
theorem records (ad : AD M) (u : DegreeMap J) (d : High J P C)
    (p : TLe C B) (q : Root J P B R) (w : StableLabel J B)
    (b : TLe B O) (o : StableLabel J O) (e : J O = J B) (a : Implementation g D₀) :
    AE (RecordsAt D₀ J P C B O R) ∨ ∃ i j, obstruction D₀ O B P i j := by
  apply (all_rows ad d (p.trans b) b (R:=R) ⟨q.1,e.trans q.2⟩ (a.samplersAt P)).imp_left
  intro noAlarm
  obtain ⟨α,β⟩ := a.channel ad q.1 B
  have t := β.labels ad u w b o
  have m := meets ad u d p q w a
  apply (((random_ae (join B R)).both noAlarm).both (t.both m)).mono
  rintro Z ⟨⟨r,z⟩,l,y⟩ i j
  let s := D₀.seed B R Z
  obtain ⟨v,h,k,f⟩ := α Z r
  have hc : D₀.Coherent J P s := ⟨by rw [show D₀.root s = R from k];exact q,
    fun i => (l i).1,fun j => (l j).2.1⟩
  have right := (Classical.choice v).raised_read ad d h p f hc
    ((l i).2.2.1.trans (e.trans (l i).1.symm)) ((l j).2.2.2.trans (e.trans (l j).2.1.symm))
  have no := z (converted a.code (a.encoded q.1) (a.encoded r) B) i j
  have low : ¬D₀.Common s i j := fun ⟨V,t,h,p⟩ => p ((y i j).2.2 V t h)
  obtain ⟨ed,fresh⟩ := right
  obtain ⟨original,read⟩ := (fresh.resolve_left no).resolve_left low
  have rep : D₀.outputs B R i j Z = D₀.report s i j :=
    congrArg (fun v => {D₀.report s i j with root := v}) k.symm
  have ex := original.2.2.2.2.1
  rw [k] at ex ed
  exact ⟨ex,ed,y i j,original,(original.read d).trans (congrArg some rep.symm),
    read.trans (congrArg some rep.symm)⟩

end Product

end Directed
