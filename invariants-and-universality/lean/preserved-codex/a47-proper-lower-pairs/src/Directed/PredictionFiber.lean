import Directed.Prediction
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


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
variable {τ : N M → Real M → N M} {p₀ : N M → Real M → N M → N M}

theorem piece_injective (a : 0 < d) (x₀ : piece F τ p₀ d i w X) (y₀ : piece F τ p₀ d i w Y)
    (h : column (F X) i = column (F Y) i) : X = Y := by
  let n := lo (hi w)
  have e : signal F τ i X = signal F τ i Y := by
    rw [signal,signal,x₀.1,y₀.1,h]
  have v (j : N M) :
      Cyl X (times (plus n j) d) = Cyl Y (times (plus n j) d) := by
    apply IU823FO.D.ind
      (r:=fun j => Cyl X (times (plus n j) d) = Cyl Y (times (plus n j) d)) _ _ _ j
    · let b := timesD ((Num.const n).add (Num.norm (V.root M))) (Num.const d)
      exact (cylD (RV.const X) b).eq (cylD (RV.const Y) b)
    · rw [p0]
      exact x₀.2.1.trans y₀.2.1.symm
    intro j p
    have r := x₀.2.2 _ (leP n j)
    have s := y₀.2.2 _ (leP n j)
    unfold Right at r s
    rw [ps,←r,←s,e,p]
  apply Real.by_bit
  intro j
  have b : plus n (S j) ≤ times (plus n (S j)) d := by
    have l := Energy.left_mono (plus n (S j)) (show (1 : N M) ≤ d from Sle.mpr a)
    rwa [times_one] at l
  have y := own Y (times (plus n (S j)) d)
  rw [←v] at y
  exact agreeCyl y j (tll (next j) (ll (leQ _ _) b))

theorem revealed_numbered (f : MapD F) (a : TagD τ) (r : PredictD p₀) (l : 0 < d)
    (e : AE (fun x => ∀ i, i < k → Revealed F τ p₀ d i x)) : Numbered k F :=
  ⟨_,pieceD f a r d,e.mono (fun _ q i b => piece_exists (q i b)),
    fun _ _ _ _ _ => piece_injective l⟩

/-- A family of restricted laws with finite density bounds cannot
carry any part of the diffuse observation law. The bound may depend
on both the label and the member of the family. -/
theorem free_null (ad : AD M) (f : MapD F) (v : Diffuse k F)
    (a : TagD τ) {U : N M → N M → Real M → Prop} (t : Requests M U)
    (q : ∀ i, i < k → ∀ j, ∃ l, JointCap (signal F τ i) (U i j) l) :
    AE (fun x => ∀ i, i < k → ∀ j, ¬U i j x) := by
  let L := fun z x => lo z < k → ¬U (lo z) (hi z) x
  have d : ChoiceDef M L :=
    fun z x => (z.lo.lt (Num.const k)).imp (t z.lo z.hi x).neg
  have l (z) : AE (L z) := by
    by_cases b : lo z < k
    · obtain ⟨l,r⟩ := q (lo z) b (hi z)
      have p := cap_null ad (fun x => signalD f a (Num.const _) x)
        (fun x => t (Num.const _) (Num.const _) x) (signal_diffuse v τ b) r
      exact p.mono fun _ g _ => g
    exact (random_ae (sample z)).mono fun _ _ h => (b h).elim
  apply (all_fair ad d l).mono
  intro x w i r j
  have h := w (cp i j)
  simp only [L,lo_cp,hi_cp] at h
  exact h r

end Predictor

end Directed
