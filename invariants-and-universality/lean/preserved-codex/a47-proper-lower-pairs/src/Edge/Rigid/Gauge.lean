import Edge.Rigid.Shift
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge.Rigid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w q r x y z : N M} {a b c f o : Fn M}
variable {p p' : Γ → N M}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
open Directed.Product Directed.Product.Letter Directed.Product.PrimeRow
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}

/-- Squared displacement under simultaneous translation of the
digit and of a cyclic auxiliary coordinate. -/
structure Gauge (n q : N M) (op D₀ : N M → N M → N M) : Prop where
  coded : Matrix D₀
  zero : ∀ {e}, e < n → (∀ x, x < n → op e x = x) → D₀ e 0 = 0
  compose : ∀ {x y i j}, x < n → y < n → i < q → j < q →
    D₀ (op x y) (cyc q i j) ≤ 2 * (D₀ x i + D₀ y j)
  back : ∀ {x y i j}, x < n → y < n → i < q → j < q →
    D₀ y j ≤ 2 * (D₀ x i + D₀ (op x y) (cyc q i j))

def price (q t : N M) := 2*(t + stretch (10*t) (q+q))

theorem cheap_selection (d : Matrix D₀)
    (w : ∀ x, x < n → ∃ j, j < q ∧ D₀ x j ≤ t) :
    ∃ f : Fn M, Inside f ∧ ∀ x, x < n → f x < q ∧ D₀ x (f x) ≤ t := by
  let P := fun i j => j < q ∧ D₀ i j ≤ t
  have p (i) : LocalPred M (P i) :=
    fun j => (j.lt (Num.const _)).and ((d (Num.const i) j).le (Num.const _))
  refine ⟨fun x => minim (P x),graph_exists ?_,fun x l => (min_spec (p x) (w x l)).1⟩
  let v := Num.norm (V.root M)
  let z := Num.norm (V.last (base M))
  exact minD (P:=fun x => P (asN M x))
    ((z.lt (Num.const _)).and ((d v.up z).le (Num.const _)))

theorem Gauge.untwist (d : Gauge n q op D₀) (m : Matrix op) (a : Row n q op)
    (p : Prime q) (w : ∀ x, x < n → ∃ j, j < q ∧ D₀ x j ≤ t)
    (l : x < n) : D₀ x 0 ≤ price q t := by
  obtain ⟨e,u,L,R⟩ := a.unit m
  obtain ⟨f,c,v⟩ := cheap_selection d.coded w
  have z := llt (zle _) p.1
  by_cases h : Character n q op f
  · have b := (v _ l).2
    rw [a.rigid h l] at b
    apply ll b
    apply ll (leP t (stretch (10*t) (q+q)))
    apply ll (leP _ (t + stretch (10*t) (q+q)))
    exact .inl (by unfold price;rw [plus_eq,plus_eq];grind only)
  have g : ∃ i j, i < n ∧ j < n ∧ f (op i j) ≠ cyc q (f i) (f j) := by
    apply Classical.byContradiction
    intro hv
    exact h ⟨c,fun l => (v _ l).1,fun {i j} y r =>
      Classical.byContradiction fun k => hv ⟨i,j,y,r,k⟩⟩
  obtain ⟨i,j,i',j',r⟩ := g
  have ij := a.latin.closed i' j'
  obtain ⟨b,b',b₀⟩ := rotate (v _ ij).1 (cyc_spec (v _ i').1 (v _ j').1).1
  have b₁ : b ≠ 0 := by
    intro t
    rw [t,cyc_zero (v _ ij).1] at b₀
    exact r b₀
  have k : D₀ e b ≤ 10*t := by
    have T := d.back ij u (v _ ij).1 b'
    rw [R _ ij,b₀] at T
    apply ll T
    have y := ll (d.compose i' j' (v _ i').1 (v _ j').1)
      (Energy.left_mono 2 (sum_mono (v _ i').2 (v _ j').2))
    apply ll (Energy.left_mono 2 (sum_mono (v _ ij).2 y))
    simp only [mul_eq,plus_eq]
    exact .inl (by grind only)
  have B (j) (j' : j < q) : D₀ e j ≤ stretch (10*t) (q+q) :=
    stays p b' b₁ (Matrix.row d.coded e) (by rw [d.zero u L];exact zle _) k
      (fun y y' => by have T := d.compose u u y' b';rw [L _ u] at T;exact T) j'
  obtain ⟨j,j',j₀⟩ := rotate (v _ l).1 z
  have y := d.compose l u (v _ l).1 j'
  rw [R _ l,j₀] at y
  exact ll y (Energy.left_mono 2 (sum_mono (v _ l).2 (B _ j')))

end Edge.Rigid
