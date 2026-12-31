import Edge.Rigid.Cluster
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

open Directed.Design
open RR.Internal.Reading
open FirstJump.Scalar.Internal (NonDyadic random_nondyadic)
variable {X Y E O L : Real M} {α : Fn M}
variable {x₀ y₀ z₀ : Γ → Real M}
set_option maxHeartbeats 300000

namespace Task
variable (T : Task M)

def group (r s m d P Q : N M) :=
  cohort d r (T.neg r s m d P) (T.holes r s m d P Q)

theorem group_in (r s m d P Q i : N M) : Inside (T.group r s m d P Q i) :=
  cohort_inside (T.neg_mat _ _ _ _ _) (T.holes_mat _ _ _ _ _ _) _ _ _

theorem forced (l : k ≤ m) (w : volume (letters M) m = volume (letters M) k*d)
    (v : T.n ≤ k) (e : s ≤ m) (b : accommodates (letters M) m s) (p : 0 < d)
    (h : let z := totalMat d d (T.holes r s m d P Q)
         2*(2*(loss T.prime*z)+z) < d*d) :
    ∃ i, d < 2 * sigma d (T.group r s m d P Q i) := by
  let H := T.neg r s m d P
  let K := T.holes r s m d P Q
  have a : Matrix H := T.neg_mat _ _ _ _ _
  have c : Matrix K := T.holes_mat _ _ _ _ _ _
  have f : totalMat d d K < d*d := by
    apply llt _ h
    apply ll (leQ _ _)
    exact ll (Directed.Product.grow (Directed.PrefixGap.two_pos M) _) (.inl (by rw [times_comm];rfl))
  obtain ⟨x,y,u,o,g⟩ := nonempty_mat c p f
  obtain ⟨R,Z,R₁,Z₁,t⟩ := T.gap_zero g
  have A := (get_located l w u R₁).1
  have B := (get_located l w o Z₁).1
  obtain ⟨i,_,j⟩ := one_cluster a p r
  refine ⟨i,cluster_large a c (ll j ?_) h⟩
  have z := T.correct l w v e b r R Z
  have q := actual_collision l w v T.bitVal t.2.1 T.j r
    (child_matrix (T.values .left r s m) d (rankAt k Z))
    (child_matrix (T.values .right r s m) d (T.key .right k R Z))
    (T.neg_mat r s m d (rankAt k R)) (T.holes_mat r s m d (rankAt k R) (rankAt k Z))
    (fun _ _ _ _ => T.bounded .left _ _ _ _ _)
    (fun _ _ _ _ => T.bounded .right _ _ _ _ _)
    (fun _ _ _ _ => (invAt_spec (T.bounded .label _ _ _ _ _)).1) z
  rw [A,B] at q
  exact q

theorem represented (a : 0 < T.group r s m d P Q i x) :
    SamePrefix r (T.neg r s m d P i) (T.neg r s m d P x) ∧
    ∃ R Z Y U V, rankAt m R = Letter.pack d P x ∧ NonDyadic R ∧ T.scopedAt r s R Z Y U V := by
  obtain ⟨h,y,_,q⟩ := cohort_read a
  obtain ⟨R,Z,u,_,l,_,Y,U,V,v⟩ := T.gap_zero q
  exact ⟨h,R,Z,Y,U,V,u,l,v⟩

theorem one_member (a : d < 2 * sigma d (T.group r s m d P Q i)) :
    ∃ x, x < d ∧ 0 < T.group r s m d P Q i x := by
  apply Classical.byContradiction
  intro h
  have z := sigma_eq (T.group_in r s m d P Q i) (inside_const 0) (n:=d)
    (fun x l => ((zle _).resolve_right (fun p => h ⟨x,l,p⟩)).symm)
  rw [z,sum_const,show 2*(d*0) = 0 by grind only] at a
  exact lt0 _ a
end Task
end Edge.Rigid
