import Directed.RatioNull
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
variable {T : N M → Real M → Real M}

def DigitLow (f : Fn M) (d i l : N M) (x : Real M) :=
  ∀ s, ∃ n, ∀ j, n ≤ j → limited f j i (viewAt f j i x) x (times s d) l

theorem multiple (a : 0 < d) (m : N M) : ∃ s, times s d ≤ m ∧ m < plus (times s d) d := by
  apply IU823FO.D.ind (r:=fun m => ∃ s, times s d ≤ m ∧ m < plus (times s d) d) _ _ _ m
  · apply IU823FO.D.exN
    let n := (Num.norm (V.root M)).up
    let u := timesD (Num.norm (V.last (base M))) (Num.const d)
    exact (u.le n).and (n.lt (u.add (Num.const d)))
  · refine ⟨0,?_,?_⟩
    · rw [times_comm,times_zero];exact refl _
    rw [times_comm,times_zero,zp]
    exact a
  rintro m ⟨s,h,l⟩
  have r := Sle.mpr l
  rcases r with e|v
  · refine ⟨S s,?_,?_⟩
    · rw [timesS,←e];exact refl _
    rw [timesS,←e]
    have q := strictR (S m) a
    rwa [p0] at q
  exact ⟨s,ll h (le_of_lt (next _)),v⟩

theorem stretch_later (u : m ≤ n) (w : N M) : stretch w m ≤ stretch w n := by
  obtain ⟨i,rfl⟩ := apart u
  rw [stretch_assoc]
  exact Reading.stretch_ge _ _

theorem low_fill (h : Inside f) (a : 0 < d) (u : DigitLow f d i l X) :
    Low f i (plus l d) X := by
  intro m
  obtain ⟨s,r,v⟩ := multiple a m
  obtain ⟨n,q⟩ := u s
  refine ⟨n,fun j t => ?_⟩
  let y := viewAt f j i X
  have c : Region M (cell f j i y) := cellR h j i y
  have e : overlap f j i y X m ≤ overlap f j i y X (times s d) :=
    size_mono (blockR c X m) (blockR c X (times s d)) _ fun _ g => ⟨g.1.mono r,g.2⟩
  unfold limited
  apply ll (stretch_mono _ e)
  apply ll (stretch_later (le_of_lt v) _)
  rw [stretch_assoc,stretch_assoc]
  exact stretch_mono d (q j t)

theorem diffuse_ratio (ad : AD M) (g : FamilyD M T) (h : Inside f) (a : Fits f k T)
    (v : ∀ i, i < k → ∀ Y, AE (fun x => T i x ≠ Y)) :
    AE (fun x => ∀ i, i < k → ∀ d, 0 < d → ¬∃ l, DigitLow f d i l x) := by
  let L := fun i x => i < k → ¬∃ l, Low f i l x
  have p : ChoiceDef M L := by
    intro Γ A _ _ i x
    apply IU823FO.D.imp (i.lt (Num.const k))
    apply IU823FO.D.neg
    apply IU823FO.D.exN
    exact lowD h i.up (Num.norm (V.last A)) x.up
  have q (i) : AE (L i) := by
    by_cases e : i < k
    · exact (low_null ad g h a e (v i e)).mono fun _ w _ => w
    exact (random_ae (sample i)).mono fun _ _ z => (e z).elim
  apply (all_fair ad p q).mono
  rintro x w i b d t ⟨l,u⟩
  exact w i b ⟨plus l d,low_fill h t u⟩

end Predictor

end Directed
