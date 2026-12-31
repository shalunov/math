import Edge.Rigid.AlignedD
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

def Wins (d q : N M) (T : N M → N M → N M) :=
  ∀ U V W : M.obj, (∀ x, x < d → val M W x < q) →
    Outcome d q (array M U) (array M V) T (val M W)

theorem Wins.run (w : Wins d q T) (a : Matrix F) (b : Matrix G) (s : Inside f)
    (p : ∀ x, x < d → f x < q) : Outcome d q F G T f := by
  obtain ⟨U,rfl⟩ := array_exists a
  obtain ⟨V,rfl⟩ := array_exists b
  obtain ⟨W,rfl⟩ := fun_exists s
  exact w U V W p

theorem winsD (d : Num A I₁) (t : IU823FO.V A W) (q : N M) :
    D A (fun z => Wins (I₁ z) q (array M (W z))) := by
  apply D.all
  apply D.all
  apply D.all
  let v := V.last A.up.up
  let x := Num.norm (V.last A.up.up.up)
  apply D.imp (D.allN ((x.lt d.up.up.up.up).imp (((FnV.rd v.up).call x).lt (Num.const q))))
  exact outcomeD (V.last A).up.up (V.last A.up).up t.up.up.up v d.up.up.up q

def Claim (B : Real M) (n t i j m l : N M) :=
  ∀ k d P Q, plus k l = m → volume (letters M) m = volume (letters M) k*d →
  ∀ W : M.obj, Aligned B n t i j k m d P Q (array M W) →
    Wins d ((design M).prime (cp n t)) (array M W)

theorem claimD (B : Real M) (n t i j m : N M) (l : Num A p) :
    D A (fun z => Claim B n t i j m (p z)) := by
  apply D.allN
  apply D.allN
  apply D.allN
  apply D.allN
  let k := (Num.norm (V.last A)).up.up.up
  let d := (Num.norm (V.last A.up)).up.up
  let P := (Num.norm (V.last A.up.up)).up
  let Q := Num.norm (V.last A.up.up.up)
  apply D.imp ((k.add l.up.up.up.up).eq (Num.const _))
  apply D.imp ((Num.const _).eq (timesD (volumeD (letters M) k) d))
  apply D.all
  let w := V.last A.up.up.up.up
  exact (alignedD B n t i j m k.up d.up P.up Q.up w).imp (winsD d.up w _)

theorem Claim.run (h : Claim B n t i j m l) (e : plus k l = m)
    (r : volume (letters M) m = volume (letters M) k*d) (z : Matrix T)
    (c : Aligned B n t i j k m d P Q T) : Wins d ((design M).prime (cp n t)) T := by
  obtain ⟨W,rfl⟩ := array_exists z
  exact h k d P Q e r W c

theorem one_term (s : Inside f) : sigma 1 f = f 0 := by
  change sigma (S 0) f = _
  rw [sigmaS s,sigma0 s,zp]

theorem first_sum (a : Matrix F) : meanSum 1 F = F 0 := funext fun j => one_term (col a j)

theorem at_leaf (m : Matrix T) (p : T 0 0 < 1) (q : N M) : Wins 1 q T := by
  intro U V W _
  have a : Matrix (array M U) := array_inside U
  have b : Matrix (array M V) := array_inside V
  have c := val_inside W
  have d : Matrix (fee q (array M U) (array M V) T (val M W)) := fee_matrix a b m c q
  have v : Inside (fun x => offsetGap q (val M W x)
      (meanSum 1 (array M U)) (meanSum 1 (array M V))) :=
    graph_exists (offsetD (mean_in a _) (mean_in b _) q ((FnV.fixed c).call (Num.norm (IU823FO.V.root M))))
  have z : T 0 0 = 0 := anti (ltS.mp p) (zle _)
  unfold Outcome bottom totalMat raw top base2
  rw [one_term (raw_in b q),one_term v,one_term (d.total 1),one_term (d.row 0),first_sum a,first_sum b]
  unfold fee
  rw [z]
  exact .inl (by grind only)

end Edge.Rigid
