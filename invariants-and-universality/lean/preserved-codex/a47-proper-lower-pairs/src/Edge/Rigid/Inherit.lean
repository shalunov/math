import Edge.Rigid.Above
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

variable {T : N M → N M → N M}

theorem Outcome.reassoc (a : Outcome n q F G T f) :
    (n*n)*raw n q G+factor q*top n q F G f ≤
      (factor q*n)*bottom n q F G T f+n*base2 n q G := by
  unfold Outcome at a
  exact ll (.inl (by grind only)) (ll a (.inl (by grind only)))

theorem balance {U V E X Y Z C : N M}
    (a : (d*d)*(n*U)+C*V ≤ (C*d)*X+d*(n*Y))
    (b : (n*d)*(n*Y)+C*E ≤ C*(n*V)+(n*d)*Z) :
    (n*d)*((n*d)*U)+C*E ≤ C*((n*d)*X)+(n*d)*Z := by
  obtain ⟨i,h⟩ := apart a
  obtain ⟨j,l⟩ := apart b
  rw [plus_eq] at h l
  apply ll (leP _ (n*i+j))
  rw [plus_eq]
  exact .inl (by grind only)

theorem inherit_rows (a : Matrix F) (b : Matrix G) (m : Matrix T) (r : Matrix op)
    (s : Inside f) (t : Latin n op) (w : Refines n d T op)
    (h : ∀ x y, x < n → y < n →
      Outcome d q (child d F y) (child d G (op x y)) (subMap d T x y) (blockFn d f x)) :
    (d*d)*(n*raw (n*d) q G)+factor q*nodeCost n q d op (summary d F) (summary d G) (blockFn d f)
      ≤ (factor q*d)*bottom (n*d) q F G T f+d*(n*raw n q (summary d G)) := by
  have u : Inside (fun j => raw d q (child d G j)) :=
    Matrix.total (f:=blockFn d (fun i => mass2 q (G i))) (block_matrix (raw_in b q) d) d
  have v : Inside (fun j => base2 d q (child d G j)) := raw_in (summary_matrix b d) q
  have A : Matrix (over op (fun j => raw d q (child d G j))) := over_matrix r u
  have V : Matrix (over op (fun j => base2 d q (child d G j))) := over_matrix r v
  have e := mat_combine A (above_matrix a b r s d q) (children_matrix a b m r s d q)
    V n (d*d) (factor q) (factor q*d) d (fun x y l p => (h x y l p).reassoc)
  rw [over_eq t r u,over_eq t r v,above_eq a b r s,←bottom_pack a b m r s q w,
    ← raw_pack b n d q] at e
  exact e

/-- Actual induction step from the suffixes through the concrete
two-presentation digit rule. The same prime-dependent factor is
retained, independently of the number of levels. -/
theorem inherit_actual {u v : Fn M} {B : Real M}
    (a : Inside u) (b : Inside v) (h : t ≤ 1)
    (z : Directed.ask (triple (letters M).project B u v) n ≠ t)
    (i j k : N M) (l : Matrix F) (r : Matrix G) (m : Matrix T) (s : Inside f)
    (y : ∀ x, x < (letters M).size k*d → f x < (design M).prime (cp n t))
    (p : Refines ((letters M).size k) d T (display B u v i j k))
    (g : ∀ x w, x < (letters M).size k → w < (letters M).size k →
      Outcome d ((design M).prime (cp n t)) (child d F w)
        (child d G (display B u v i j k x w)) (subMap d T x w) (blockFn d f x)) :
    Outcome ((letters M).size k*d) ((design M).prime (cp n t)) F G T f := by
  have c := inherit_rows l r m (display_matrix _ _ _ _ _ _) s (display_latin B u v i j k) p g
  have t := display_branch (d:=d) a b h z i j k (summary_matrix l d) (summary_matrix r d)
    (block_matrix s d) (fun _ x _ w => y _ (packed x w))
  unfold Outcome base2
  rw [top_pack l r s,mean_pack r]
  exact balance c t

end Edge.Rigid
