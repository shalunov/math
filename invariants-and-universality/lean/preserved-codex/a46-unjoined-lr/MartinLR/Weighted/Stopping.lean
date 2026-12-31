import MartinLR.Weighted.Price
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}

open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {F G P τ : Real M → N M} {c₀ : Coins m}

theorem cond_projection (c : Coins m) (f : Measured F) (v : Window c.width F)
    (u : Measured P) (w : Window n P) (l : n ≤ c.width) :
    dot c (cond c F n) P = times m (dot c F P) := by
  have h (k : N M) : n ≤ k → k ≤ c.width → dot c (cond c F k) P = dot c (cond c F n) P := by
    intro a b
    obtain ⟨d,rfl⟩ := apart a
    let A := fun i => cond c F (plus n i)
    have z : Scalar A := fun i x => condD c f ((Num.const _).add i) x
    apply D.ind (r:=fun i => plus n i ≤ c.width → dot c (A i) P = dot c (cond c F n) P) _ _ _ d b
    · let i := Num.norm (V.root M)
      exact (((Num.const _).add i).le (Num.const _)).imp ((dotScalar c z u i).eq (Num.const _))
    · intro _; rw [show A 0 = cond c F n by unfold A; rw [p0]]
    intro j ih e
    rw [ps] at e
    rw [show A (S j) = cond c F (S (plus n j)) by unfold A; rw [ps]]
    exact (drop_up c f v u (fun _ _ q => w _ _ (q.mono l)) _ (Sle.mp e)
      (fun _ => w _ _ ((flip_near _ _).mono (leP n j)))).trans (ih (le_of_lt (Sle.mp e)))
  rw [←h _ l (refl _),full_cond c v,dot_scale c m f u]

/-- The input weight is known by n, and terminal time is c.width. -/
structure Stop (c : Coins m) (n : N M) (τ : Real M → N M) : Prop where
  internal : Measured τ
  starts : ∀ x, n ≤ τ x
  ends : ∀ x, τ x ≤ c.width
  adapted : ∀ j, Local j (fun x => τ x = j)

def atTime (τ F : Real M → N M) (j : N M) (x : Real M) :=
  if τ x = j then F x else 0
def stopped (c : Coins m) (τ F : Real M → N M) (x : Real M) :=
  cond c F (τ x) x
theorem stoppedM (c : Coins m) (a : Measured τ) (u : Measured F) :
    Measured (stopped c τ F) := fun x => condD c u (a x) x
theorem atScalar (a : Measured τ) (u : Measured F) :
    Scalar (atTime τ F) := fun i x => Num.cond ((a x).eq i) (u x) (Num.const _)

theorem Stop.atWindow (a : Stop c₀ n τ) (w : Window n P) (i : N M) :
    Window i (atTime τ P i) := by
  intro x y h
  have v : τ x = i ↔ τ y = i :=
    ⟨a.adapted i x y h,a.adapted i y x (fun j l => (h j l).symm)⟩
  unfold atTime
  by_cases e : τ x = i
  · rw [ite_eq_left e,ite_eq_left (v.mp e),w x y (h.mono (e ▸ a.starts x))]
  rw [ite_eq_right e,ite_eq_right (mt v.mpr e)]

theorem Stop.sum (a : Stop c₀ n τ) (u : Measured F) :
    partialSum (atTime τ F) (S c₀.width) = F := by
  funext x
  have h : Inside (fun i => atTime τ F i x) :=
    graph_exists (atScalar a.internal u (Num.norm (V.root M)) (RV.const _))
  have z : atTime τ F (τ x) x = F x := ite_eq_left rfl
  apply anti
  · rw [←z]
    exact singleton_sigma h _ (fun j e => ite_eq_right (Ne.symm e))
  rw [←z]
  exact summand h (ltS.mpr (a.ends x))

theorem Stop.branch (a : Stop c₀ n τ) (f : Measured F) (v : Window c₀.width F)
    (u : Measured P) (w : Window n P) (l : x ≤ c₀.width) :
    dot c₀ (atTime τ (stopped c₀ τ F) x) P = times m (dot c₀ (atTime τ F x) P) := by
  have b : Measured (atTime τ P x) := Scalar.row (atScalar a.internal u) _
  have l' : dot c₀ (atTime τ (stopped c₀ τ F) x) P =
      dot c₀ (cond c₀ F x) (atTime τ P x) := by
    unfold dot
    apply congrArg (Energy.mass c₀)
    funext r
    unfold atTime stopped
    by_cases e : τ r = x
    · rw [ite_eq_left e,ite_eq_left e,e]
    rw [ite_eq_right e,ite_eq_right e,times0,times_zero]
  rw [l',cond_projection c₀ f v b (a.atWindow w _) l]
  apply congrArg (times m)
  unfold dot
  apply congrArg (Energy.mass c₀)
  funext r
  unfold atTime
  split
  · rfl
  rw [times0,times_zero]

/-- Exact weighted stopping for internal lengths, including the last
information horizon. The conditional sum has denominator m. -/
theorem stopping (a : Stop c₀ n τ) (f : Measured F) (v : Window c₀.width F)
    (u : Measured P) (w : Window n P) :
    dot c₀ (stopped c₀ τ F) P = times m (dot c₀ F P) := by
  have z : Measured (stopped c₀ τ F) := stoppedM _ a.internal f
  have p (H : Real M → N M) (b : Measured H) :
      dot c₀ H P = sigma (S c₀.width) (fun i => dot c₀ (atTime τ H i) P) :=
    (congrArg (fun J => dot c₀ J P) (a.sum b).symm).trans (dot_partial c₀ (atScalar a.internal b) u _)
  have e (H : Real M → N M) (b : Measured H) : Inside (fun i => dot c₀ (atTime τ H i) P) :=
    graph_exists (dotScalar c₀ (atScalar a.internal b) u (Num.norm (V.root M)))
  rw [p _ z,p F f,←sigma_times _ (e _ f)]
  exact sigma_eq (e _ z) (mult_in (e _ f) _) fun _ l => a.branch f v u w (ltS.mp l)

end MartinLR.Weighted
