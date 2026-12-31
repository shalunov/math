import Directed.ObservationRows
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
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {D₀ E R₀ S₀ : Real M → Prop} {L r : N M}
variable {R : N M → N M → Real M → Prop} {P₀ : N M → Prop} {Q₀ : N M → N M → Prop}

def pick (R : N M → N M → Real M → Prop) (Q₀ : N M → N M → Prop)
    (j : N M) (x : Real M) :=
  gather (fun v y => Q₀ j v ∧ R j v y) (S (lastWord j)) x

theorem pick_price (h : RowsAt F D f R) (u : Region M E) (r : Local (f j) E)
    (d : SeqDef M Q₀) (p : ∀ v, Q₀ j v → supports f R E α β j v) :
    Region M (pick R Q₀ j) ∧ Local (f j) (pick R Q₀ j) ∧
    Paid (pick R Q₀ j) E α β (f j) := by
  let K := fun v x => Q₀ j v ∧ R j v x
  have c : ChoiceDef M K := fun v x =>
    (d (Num.const j) v).and (h.test (Num.const j) v x)
  have l (v) : Local (f j) (K v) := fun _ _ a b => ⟨b.1,h.clopen j v _ _ a b.2⟩
  have y : Disjoint K := fun _ _ _ a b => h.disjoint j _ _ _ a.2 b.2
  refine ⟨chooseR (gatherD c) _,gather_local l _,paid_gather c l y u r ?_ _⟩
  intro v
  by_cases a : Q₀ j v
  · have z : K v = R j v := by funext x;exact propext ⟨And.right,fun t => ⟨a,t⟩⟩
    rw [z]
    exact p v a
  have t : size (K v) (f j) = 0 :=
    Card.value (Card.zero (by rintro _ ⟨_,_,b,_⟩;exact a b))
  unfold Paid
  rw [t,←MartinLR.Grid.mul_eq,times_zero];exact zle _

theorem pick_close (h : RowsAt F D f R) (Q₀ : N M → N M → Prop) (j : N M) :
    approx (fun x => D x ∧ Q₀ j (Cyl (F x) j)) (pick R Q₀ j) (S j) := by
  apply (h.correct j).sub
  intro x n t
  apply n
  constructor
  · rintro ⟨u,v⟩
    exact ⟨_,ltS.mpr (level_le _ _ ⟨_,rfl⟩),v,(t _).mpr ⟨u,rfl⟩⟩
  rintro ⟨w,_,q,p⟩
  obtain ⟨d,rfl⟩ := (t w).mp p
  exact ⟨d,q⟩

def earliest (Q₀ : N M → N M → Prop) (P₀ : N M → Prop) (m n j v : N M) :=
  P₀ (Cyl (sample v) m) ∧ Q₀ j v ∧
    ∀ i, n ≤ i → i < j → ¬Q₀ i (Cyl (sample v) i)

theorem earliestD (g : SeqDef M Q₀) (d : LocalPred M P₀) (m n : N M) :
    SeqDef M (earliest Q₀ P₀ m n) := by
  intro Γ A _ _ j v
  apply IU823FO.D.and (d (cylD (sampleD v) (Num.const m)))
  apply IU823FO.D.and (g j v)
  apply IU823FO.D.allN
  let i := Num.norm (V.last A)
  exact ((Num.const n).le i).imp ((i.lt j.up).imp (g i (cylD (sampleD v.up) i)).neg)

theorem earliest_iff (Q₀ : N M → N M → Prop) (P₀ : N M → Prop) (n : N M)
    (h : m ≤ j) (Y : Real M) :
    earliest Q₀ P₀ m n j (Cyl Y j) ↔
      P₀ (Cyl Y m) ∧ Q₀ j (Cyl Y j) ∧ ∀ i, n ≤ i → i < j → ¬Q₀ i (Cyl Y i) := by
  have z (i) (l : i ≤ j) : Cyl (sample (Cyl Y j)) i = Cyl Y i :=
    (cyl_eq ((agreeCyl (sample_mem (Cyl Y j))).mono l)).symm
  unfold earliest
  rw [z _ h]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨a,b,fun i e t => by rw [←z i (le_of_lt t)];exact c i e t⟩
  rintro ⟨a,b,c⟩
  exact ⟨a,b,fun i e t => by rw [z _ (le_of_lt t)];exact c i e t⟩

end Predictor

end Directed
