import Edge.Rigid.Mask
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
set_option maxHeartbeats 75000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}
variable {F G H J : N M → N M → N M}
open Directed.Tensor
variable {T : N M → N M → N M} {u v : Fn M} {B R Z : Real M}
variable {P Q : N M}
variable {U V W : Γ → M.obj} {I₁ I₂ I₃ I₄ I₅ I₆ : Γ → N M}

variable {g : Fn M}

theorem twin (u : x < q) (v : y < q) (w : i < q) (p : j < q) (e : i ≠ j) :
    1 ≤ miss x y + miss (cyc q x i) (cyc q y j) := by
  by_cases a : x = y
  · subst y
    have r : cyc q x i ≠ cyc q x j := fun g => e (cyc_cancel u w p g)
    rw [miss,miss,ite_eq_right r]
    exact leQ _ _
  rw [miss,ite_eq_right a];exact leP _ _

theorem separation (a : Inside f) (b : Inside g) (p : 0 < q)
    (u : ∀ i, i < n → f i < q) (v : ∀ i, i < n → g i < q)
    (l : j < n) (e : f j ≠ g j) :
    pow n ≤ 2*sigma (pow n) (separated q n f g) := by
  let P := fun k => k ≤ n → j < k → pow k ≤ 2*sigma (pow k) (separated q k f g)
  apply D.ind (r:=P) _ _ _ n (refl _) l
  · let i := Num.norm (V.root M)
    let r := Num.norm (V.last (base M))
    have d : FnV (base M) (fun z => separated q (asN M z) f g) :=
      missD (projectD q r (FnV.fixed a) i.up) (projectD q r (FnV.fixed b) i.up)
    exact (i.le (Num.const _)).imp (((Num.const _).lt i).imp
      ((powNum i).le (timesD (Num.const 2) (sigmaD (powNum i) d))))
  · intro _ t;exact (lt0 _ t).elim
  intro k ih c h
  have m := Sle.mp c
  have z := separated_in a b q (S k)
  have Z : Inside (fun i => separated q (S k) f g (plus (pow k) i)) :=
    graph_exists ((FnV.fixed z).call ((Num.const _).add (Num.norm (V.root M))))
  rw [pow_next,suffix z,plus_eq (sigma _ _) _,←sum_add z Z]
  have K (r : N M) := project_range a p (n:=k) (fun i h => u i (tll h (.inr m))) r
  have L (r : N M) := project_range b p (n:=k) (fun i h => v i (tll h (.inr m))) r
  by_cases t : f k = g k
  · have s : j < k := (ltS.mp h).resolve_left fun z => e (z.symm ▸ t)
    have d := separated_in a b q k
    have Y := sigma_eq (add_in z Z) (add_in d d) (n:=pow k) (by
      intro i l
      have E : cyc q (projection q i f k) (g k) = cyc q (projection q i g k) (g k) ↔
          projection q i f k = projection q i g k :=
        ⟨fun a => ((cyc_latin _).cancel (K i) (v _ m) (L i) (v _ m) (.inr rfl) a).1,fun e => by rw [e]⟩
      simp only [separated,project_left a _ l,project_left b _ l,project_right a _ l,
        project_right b _ l,t,miss,E])
    rw [Y,sum_add d d]
    have q₀ := ih (.inr m) s
    apply ll (sum_mono q₀ q₀)
    exact .inl (by rw [plus_eq];grind only)
  have B := sigma_mono (inside_const 1) (add_in z Z) (n:=pow k) (by
    intro i l
    unfold separated
    rw [project_left a _ l,project_left b _ l,project_right a _ l,project_right b _ l]
    exact twin (K _) (L _) (u _ m) (v _ m) t)
  rw [sum_const,←mul_eq,times_one] at B
  apply ll (sum_mono B B)
  exact .inl (by rw [plus_eq];grind only)

end Edge.Rigid
