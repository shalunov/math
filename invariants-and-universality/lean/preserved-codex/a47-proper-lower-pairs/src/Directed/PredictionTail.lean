import Directed.Adjacent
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

def Free (f : Fn M) (i : N M) (X : Real M) (b : N M) :=
  ∃ t, ∀ n, t ≤ n → Flat f i X (times n (S b)) b

theorem tail (h : Inside f) (a : S 1 ≤ b₀) (u : Three f i X b₀) :
    (∃ t, ∀ n, t ≤ n → Strong f i X (times n (S b₀)) (S b₀)) ∨ Free f i X b₀ := by
  obtain ⟨t,v⟩ := join_pairs h a u
  let P := fun n => Strong f i X (times n (S b₀)) (S b₀)
  have p : LocalPred M P := fun n => strongD h i X _ (timesD n (Num.const _))
  have q (j : N M) : P t ↔ P (plus t j) := by
    apply IU823FO.D.ind (r:=fun j => P t ↔ P (plus t j)) _ _ _ j
    · exact (p (Num.const t)).iff (p ((Num.const t).add (Num.norm (V.root M))))
    · rw [p0]
    intro j y
    rw [ps]
    exact y.trans (v _ (leP t j)).2
  have g (n) (r : t ≤ n) : P t ↔ P n := by
    obtain ⟨j,rfl⟩ := apart r
    exact q j
  by_cases y : P t
  · exact .inl ⟨t,fun n r => (g n r).mp y⟩
  exact .inr ⟨t,fun n r => (v n r).1.resolve_left (mt (g n r).mpr y)⟩

/-- A single fixed predictor suffices, including at nonstandard
widths. Every remaining path has to be flat with unbounded ratios.
There are no assumptions of kernel convergence or absolute continuity
in this alternative. -/
theorem prediction_alternative (ad : AD M) (g : MapD F) (v : Diffuse k F)
    (a : TagD τ) (h : Inside f) (z : Fits f k (signal F τ)) (b : S 1 ≤ b₀) :
    AE (fun x => ∀ i, i < k → Three f i x b₀ →
      Revealed F τ (predict f (S b₀)) (S b₀) i x ∨
        (Free f i x b₀ ∧ ¬∃ l, DigitLow f (S b₀) i l x)) := by
  have s : FamilyD M (signal F τ) := signalD g a
  have r := diffuse_ratio ad s h z (fun i t => signal_diffuse v τ t)
  apply ((fits_eventually ad s h z).both r).mono
  rintro x ⟨⟨n,e⟩,w⟩ i t y
  exact (tail h b y).imp
    (strong_tail h (fun j l => e j l i t))
    (fun q => ⟨q,w i t _ (ltS.mpr (zle _))⟩)

def Irregular (f : Fn M) (i : N M) (X : Real M) (b : N M) :=
  ¬Three f i X b ∨ (Free f i X b ∧ ¬∃ l, DigitLow f (S b) i l X)

theorem unnumbered_irregular (ad : AD M) (g : MapD F) (v : Diffuse k F)
    (w : ¬ Numbered k F) (a : TagD τ) (h : Inside f)
    (z : Fits f k (signal F τ)) (b : S 1 ≤ b₀) :
    Positive (fun x => ∃ i, i < k ∧ Irregular f i x b₀) := by
  apply Classical.byContradiction
  intro q
  have c : AE (fun x => ¬∃ i, i < k ∧ Irregular f i x b₀) := by
    intro n
    have y : Thin (fun x => ∃ i, i < k ∧ Irregular f i x b₀) n :=
      not_not.mp fun l => q ⟨n,l⟩
    exact y.sub fun _ y => not_not.mp y
  apply w
  apply revealed_numbered g a (predictD h (S b₀)) (ltS.mpr (zle _))
  apply (c.both (prediction_alternative ad g v a h z b)).mono
  rintro x ⟨s,t⟩ i u
  have e : Three f i x b₀ := not_not.mp fun l => s ⟨i,u,.inl l⟩
  exact (t i u e).resolve_right fun y => s ⟨i,u,.inr y⟩

end Predictor

end Directed
