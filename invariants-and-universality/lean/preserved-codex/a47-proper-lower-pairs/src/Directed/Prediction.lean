import Directed.JointDiffuse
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

def TagD (τ : N M → Real M → N M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M},
    Num A i → RV A x → Num A (fun w => τ (i w) (x w))

def PredictD (p₀ : N M → Real M → N M → N M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i n : Γ → N M} {x : Γ → Real M},
    Num A i → RV A x → Num A n → Num A (fun w => p₀ (i w) (x w) (n w))

def signal (F : Real M → Real M) (τ : N M → Real M → N M)
    (i : N M) (x : Real M) :=
  join (token (τ i x)) (column (F x) i)

theorem signalD (f : MapD F) (a : TagD τ) : FamilyD M (signal F τ) :=
  fun i x => (tokenD (a i x)).join (columnD (f x) i)

theorem signal_diffuse (v : Diffuse k F) (τ : N M → Real M → N M)
    (b : i < k) (Y : Real M) :
    AE (fun x => signal F τ i x ≠ Y) := by
  apply (v (degree (sndTape Y))).mono
  intro x e h
  apply e _ b
  rw [←h,signal,snd_join]

/-- At depth n the predictor is supplied the observation and
exactly the prefix through the preceding n digits. It predicts the
extended prefix, with d bits in each digit. -/
def Right (F : Real M → Real M) (τ : N M → Real M → N M)
    (p₀ : N M → Real M → N M → N M) (d i n : N M) (x : Real M) :=
  p₀ i (signal F τ i x) (Cyl x (times n d)) = Cyl x (times (S n) d)

theorem rightD (f : MapD F) (a : TagD τ) (r : PredictD p₀) (d : N M) :
    Requests M (Right F τ p₀ d) := fun i n x =>
  (r i (signalD f a i x) (cylD x (timesD n (Num.const d)))).eq
    (cylD x (timesD n.s (Num.const d)))

def Revealed (F : Real M → Real M) (τ : N M → Real M → N M)
    (p₀ : N M → Real M → N M → N M) (d i : N M) (x : Real M) :=
  ∃ n, ∀ m, n ≤ m → Right F τ p₀ d i m x

theorem revealedD (f : MapD F) (a : TagD τ) (r : PredictD p₀) (d : N M) :
    ChoiceDef M (Revealed F τ p₀ d) := by
  intro Γ A _ _ i x
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  let n := (Num.norm (V.last A)).up
  let m := Num.norm (V.last A.up)
  exact (n.le m).imp (rightD f a r d i.up.up m x.up.up)

def piece (F : Real M → Real M) (τ : N M → Real M → N M)
    (p₀ : N M → Real M → N M → N M) (d i w : N M) (x : Real M) :=
  τ i x = lo w ∧ Cyl x (times (lo (hi w)) d) = hi (hi w) ∧
    ∀ m, lo (hi w) ≤ m → Right F τ p₀ d i m x

theorem pieceD (f : MapD F) (a : TagD τ) (r : PredictD p₀) (d : N M) :
    Requests M (piece F τ p₀ d) := by
  intro Γ A _ _ _ i w x
  apply IU823FO.D.and ((a i x).eq w.lo)
  apply IU823FO.D.and ((cylD x (timesD w.hi.lo (Num.const d))).eq w.hi.hi)
  apply IU823FO.D.allN
  let j := Num.norm (V.last A)
  exact (w.hi.lo.up.le j).imp (rightD f a r d i.up j x.up)

theorem piece_exists (e : Revealed F τ p₀ d i X) :
    ∃ w, piece F τ p₀ d i w X := by
  obtain ⟨n,l⟩ := e
  exact ⟨cp (τ i X) (cp n (Cyl X (times n d))),by
    simp only [piece,lo_cp,hi_cp,true_and];exact l⟩

end Predictor

end Directed
