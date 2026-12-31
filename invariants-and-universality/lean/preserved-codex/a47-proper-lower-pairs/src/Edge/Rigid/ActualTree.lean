import Edge.Rigid.Cell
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

def leaf (B : Real M) (n t i j k m d P Q x y z : N M) :=
  z < d ∧ ∃ R Z, Trace B n t i j k m d P Q x y z R Z

def channel (B : Real M) (n t i j k m d P Q x y : N M) :=
  minim (leaf B n t i j k m d P Q x y)

theorem leafD (B : Real M) (n t i j k m d P Q : N M)
    (x : Num A I₁) (y : Num A I₂) (z : Num A I₃) :
    D A (fun w => leaf B n t i j k m d P Q (I₁ w) (I₂ w) (I₃ w)) := by
  apply D.and (z.lt (Num.const _))
  apply D.exR
  apply D.exR
  exact traceD B n t i j m (Num.const _) (Num.const _) (Num.const _) (Num.const _)
    x.up.up y.up.up z.up.up (RV.view (V.last A)).up (RV.view (V.last A.up))

theorem channel_matrix (B : Real M) (n t i j k m d P Q : N M) :
    Matrix (channel B n t i j k m d P Q) := by
  intro Γ A X Y x y
  exact minD (P:=fun z => leaf B n t i j k m d P Q (X z) (Y z))
    (leafD _ _ _ _ _ _ _ _ _ _ x.up y.up (Num.norm (V.last A)))

theorem aligned_cell (l : k ≤ m) (w : volume (letters M) m = volume (letters M) k*d)
    (a : n ≤ k) (z : mismatch B n t i (draws R) (draws Z)) (j : N M) :
    Aligned B n t i j k m d (rankAt k R) (rankAt k Z)
      (channel B n t i j k m d (rankAt k R) (rankAt k Z)) := by
  intro x y u v
  obtain ⟨R',e,r⟩ := cell_member l w u R
  obtain ⟨Z',g,s⟩ := cell_member l w v Z
  obtain ⟨t₀,b,h⟩ := tail_member l w B R' Z' i j
  let k₀ := rankAt k R
  let k₁ := rankAt k Z
  let p := leaf B n t i j k m d k₀ k₁ x y
  have h₀ : LocalPred M p := fun t => leafD B n _ _ _ _ _ _ _ _ (Num.const _) (Num.const _) t
  exact (min_spec h₀ ⟨t₀,b,R',Z',miss_cell a e.symm g.symm z,(draws_num _ _).trans e,
    (draws_num _ _).trans g,r,s,h⟩).1

theorem channel_on_cell (l : k ≤ m) (w : volume (letters M) m = volume (letters M) k*d)
    (a : n ≤ k) (z : mismatch B n t i (draws R) (draws Z)) (j : N M) (p : x < d) (b : y < d)
    (e : Located k m d x (draws R)) (g : Located k m d y (draws Z)) :
    Located k m d (channel B n t i j k m d (rankAt k R) (rankAt k Z) x y)
      (tailAt B i j (draws R) (draws Z)) := by
  obtain ⟨_,R',Z',_,P,Q,u,v,h⟩ := aligned_cell l w a z j x y p b
  have r : rankAt k R' = rankAt k R := (draws_num _ _).symm.trans P
  have s : rankAt k Z' = rankAt k Z := (draws_num _ _).symm.trans Q
  have r' : rankAt m R' = rankAt m R := by
    rw [← draws_num,← draws_num]
    exact u.trans ((congrArg (fun g => Letter.pack d g x)
      (P.trans (draws_num _ _).symm)).trans e.symm)
  have s' : rankAt m Z' = rankAt m Z := by
    rw [← draws_num,← draws_num]
    exact v.trans ((congrArg (fun g => Letter.pack d g y)
      (Q.trans (draws_num _ _).symm)).trans g.symm)
  have f := tail_in (expand_inside (letters M) R') (expand_inside (letters M) Z') B i j
  have f' := tail_in (expand_inside (letters M) R) (expand_inside (letters M) Z) B i j
  exact (numeral_same _ f f' (tail_same B i j r' s')).symm.trans
    (h.trans (congrArg (fun a => Letter.pack d a _) (numeral_same _ f f' (tail_same B i j r s))))

/-- On a cylinder where the tested answer is inactive, any concrete
finite output and candidate-label tables obey the variance estimate.
No product identities or kernel transfer assumptions occur as inputs. -/
theorem actual_tree (l : k ≤ m) (w : volume (letters M) m = volume (letters M) k*d)
    (a : n ≤ k) (h : t ≤ 1) (z : mismatch B n t i (draws R) (draws Z))
    (j : N M) (u : Matrix F) (v : Matrix G) (s : Inside f)
    (p : ∀ x, x < d → f x < (design M).prime (cp n t)) :
    Outcome d ((design M).prime (cp n t)) F G
      (channel B n t i j k m d (rankAt k R) (rankAt k Z)) f :=
  rectangle h l w (channel_matrix _ _ _ _ _ _ _ _ _ _) (aligned_cell l w a z j) u v s p

end Edge.Rigid
