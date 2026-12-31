import Edge.Rigid.Actual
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

theorem perm_onto (s : Inside f) (b : ∀ i, i < n → f i < n)
    (u : ∀ i j, i < n → j < n → f i = f j → i = j) (l : x < n) :
    ∃ i, i < n ∧ f i = x := by
  let T := fun z => ∃ j, j < n ∧ f j = z
  have c : Card T n := (segment_card _).map s u (fun _ => Iff.rfl)
  apply Classical.byContradiction
  intro y
  have t : Card (fun z => T z ∨ z = x) (S n) := c.insert y (fun _ => Iff.rfl)
  have h := t.subset (segment_card n)
    (by rintro z (⟨j,a,rfl⟩|rfl);exact b _ a;exact l)
  exact ir _ (Sle.mp h)

theorem Row.unit (a : Row n q op) (m : Matrix op) :
    ∃ e, e < n ∧ (∀ x, x < n → op e x = x) ∧ (∀ x, x < n → op x e = x) := by
  have v := a.pos
  obtain ⟨y,u,t⟩ := perm_onto (m.row 0) (fun _ h => a.latin.closed v h)
    (fun _ _ l k d => (a.latin.cancel v l v k (.inl rfl) d).2) v
  have l (x) (p : x < n) : op y x = x := by
    have c : op 0 (op y x) = op 0 x := by rw [←a.assoc v u p,t]
    exact (a.latin.cancel v (a.latin.closed u p) v p (.inl rfl) c).2
  refine ⟨_,u,l,fun x p => ?_⟩
  have r : op (op x y) y = op x y := by rw [a.assoc p u u,l _ u]
  exact (a.latin.cancel (a.latin.closed p u) u p u (.inr rfl) r).1

theorem rotate (a : i < q) (b : j < q) : ∃ t, t < q ∧ cyc q i t = j := by
  have v := cyc_latin q
  exact perm_onto (cycPC (o:=Null M) (kon q) (kon i) ident).1
    (fun _ t => v.closed a t) (fun _ _ l p => cyc_cancel a l p) b

theorem growth (u : i ≤ j) (b : N M) : stretch b i ≤ stretch b j := by
  obtain ⟨k,rfl⟩ := apart u
  rw [stretch_assoc,← power_right k]
  exact Directed.Product.grow (pow_pos _) _

theorem stays (a : Prime q) (b : x < q) (h : x ≠ 0) (s : Inside f)
    (p : f 0 ≤ t) (u : f x ≤ t)
    (v : ∀ i, i < q → f (cyc q i x) ≤ 2 * (f i + f x)) (l : i < q) :
    f i ≤ stretch t (q+q) := by
  have w (k : N M) : f (step q x k) ≤ stretch t (k+k) := by
    apply D.ind (r:=fun j => f (step q x j) ≤ stretch t (j+j)) _ _ _ k
    · let j := Num.norm (V.root M)
      exact ((FnV.fixed s).call ((FnV.fixed (step_inside q x)).call j)).le
        (stretchD (Num.const _) (j.add j))
    · change f (step q x 0) ≤ stretch t (plus 0 0)
      rw [step_zero (llt (zle _) b),zp,stretch_zero];exact p
    intro j d
    have c := v _ (step_bound (llt (zle _) b) x j)
    have g : t ≤ stretch t (j+j) := by rw [←power_right];exact Directed.Product.grow (pow_pos _) _
    have r := Energy.left_mono 2 (sum_mono d (ll u g))
    change _ ≤ stretch t (plus (S j) (S j))
    rw [step_next b,sp,ps,stretch_s,stretch_s]
    apply ll c
    apply ll r
    simp only [mul_eq,plus_eq]
    exact .inl (by grind only)
  obtain ⟨j,d,rfl⟩ := step_onto a b h l
  exact ll (w j) (growth (sum_mono (.inr d) (.inr d)) _)

end Edge.Rigid
