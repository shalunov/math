import Directed.ActualUpper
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

open Design
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
  {I D₀ : M.obj} {O : Real M}

variable {L₀ L₁ E₀ : Real M → Prop}

theorem Fair.extension {Y₀ : Real M → Real M} (m : Fair k Y₀) (v : Saturated E₀)
    (w : extensionLaw V E₀) (b : TLe B V) :
    AE (fun Z => E₀ (join V (join B (Y₀ Z)))) := by
  apply (m.1.both (m.pull w)).mono
  rintro Z ⟨e,p⟩
  have t : degree (join V (join B (Y₀ Z))) = degree (join V (Y₀ Z)) :=
    (degree_eq _ _).mpr ⟨join_le (join_l _ _) (join_le (b.trans (join_l _ _)) (join_r _ _)),
      join_le (join_l _ _) ((join_r _ _).trans (join_r _ _))⟩
  exact v _ _ (t.trans (join_congr V e)).symm p

def Events (d : Design M) (B R V : Real M) (L₀ L₁ E₀ : Real M → Prop)
    (Z : Real M) (i j : N M) :=
  let s := d.seed B R Z
  L₀ (join V (leftAt s i)) ∧ L₁ (join V (d.rightAt s j)) ∧ E₀ (d.outputs B R i j Z).pack

theorem simultaneous (ad : AD M) (r : MartinLof P R) (b : TLe B V)
    (u : Region M L₀) (v : Region M L₁) (e : Region M E₀)
    (a : Saturated L₀) (c : Saturated L₁) (m : extensionLaw V L₀) (n : extensionLaw V L₁)
    (s : (design M).eta B R E₀) :
    AE (fun Z => ∀ i j, Events (design M) B R V L₀ L₁ E₀ Z i j) := by
  let d := design M
  have t := (actual_channel ad r B).2
  let K := fun k Z => Events d B R V L₀ L₁ E₀ Z (lo k) (hi k)
  have q : ChoiceDef M K := by
    intro Γ A i z k w
    let x := RV.const (A:=A) B
    let y := RV.const (A:=A) V
    let l := Program.readoutD (RV.const (A:=A) R) (Num.const d.bits)
    let f := Program.readoutD w (Num.const d.bits)
    let p := Program.readoutD (x.join (l.join f)) (Num.const d.main)
    exact (u (y.join (x.join (permD l f k.lo)))).and
      ((v (y.join (x.join (permD l p k.hi)))).and
        (e (d.outputsD x (RV.const R) k.lo k.hi w)))
  have w (k : N M) : AE (K k) :=
    ((t.1 (lo k)).extension a m b).both (((t.2 (hi k)).extension c n b).both
      ((d.eta_iff ad e).mp s (lo k) (hi k)))
  apply (all_fair ad q w).mono
  intro Z h i j
  have y := h (cp i j)
  simpa only [K,lo_cp,hi_cp] using y

/-- Draw the upper extension first. For every eligible realized input
and every fixed actual root the same chart tape works at all positions.
The only remaining alternative is the independent-input obstruction. -/
theorem actual_experiment (ad : AD M) (g : DegreeMap J) (h : High J P C)
    (p : TLe C V) (st : ∀ X, TLe C X → StableLabel J X)
    (l : Saturated L₀) (z : Saturated L₁) (u : Region M L₀) (v : Region M L₁)
    (f : extensionLaw V L₀) (t : extensionLaw V L₁)
    (e : Region M E₀) (q : (design M).persistent J P C V E₀) :
    AE (fun Y => ∀ B, TLe B (join V Y) → TLe C B → J B = J V →
      ∀ R, Root J P B R →
        (AE (fun Z => RecordsAt (design M) J P C B (join V Y) R Z ∧
          ∀ i j, Events (design M) B R (join V Y) L₀ L₁ E₀ Z i j)) ∨
        ∃ i j, _root_.Edge.obstruction (design M) (join V Y) B P i j) := by
  apply (((st V p).both q).both ((extension_twice ad u l f).both (extension_twice ad v z t))).mono
  rintro Y ⟨⟨k,b⟩,m,n⟩ B x y w R r
  apply (actual_records ad g h y r (st B y) x
    (st _ (p.trans (join_l _ _))) (k.trans w.symm)).imp_left
  intro a
  exact a.both (simultaneous ad r.1 x u v e l z m n (b B x y w R r))

end Product

end Directed
