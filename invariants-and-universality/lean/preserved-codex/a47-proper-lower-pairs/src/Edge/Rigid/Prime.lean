import Edge.Rigid.Residue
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

/-- Every positive internal period of a nonzero residue is divisible
by the internal prime. No standardness or induction over external ℕ. -/
theorem divides_period (a : Prime q) (b : x < q) (h : x ≠ 0)
    (e : step q x n = 0) : Divides q n := by
  have v := llt (zle _) b
  let P := fun t => 0 < t ∧ step q x t = 0
  obtain ⟨m,⟨l,u⟩,z⟩ := Machine.least (P:=P)
    (let t := Num.norm (V.root M)
     ((Num.const _).lt t).and (((FnV.fixed (step_inside q x)).call t).eq (Num.const _)))
    ⟨q,v,step_full v x⟩
  have dv (i : N M) (d : step q x i = 0) : Divides m i := by
    let r := Letter.offset m i
    let k := block m i
    have g : plus (times k m) r = i := (split_spec l i).2
    have y : step q x r = 0 := by
      rw [←g,step_add v,step_mult v u,cyc_comm,cyc_zero (step_bound v _ _)] at d
      exact d
    have t := (zle r).resolve_right fun w => z r (offI l i) ⟨w,y⟩
    rw [←t,p0] at g
    exact ⟨k,g⟩
  have s : 1 < m := (Sle.mpr l).resolve_left fun p =>
    h (by rw [←step_one b,show (1 : N M) = m from p,u])
  have g : m = q := anti ((total _ _).resolve_right (fun t => z q t ⟨v,step_full v _⟩))
    ((total _ _).resolve_right fun t => a.2 _ t ⟨s,dv _ (step_full v _)⟩)
  rw [←g]
  exact dv _ e

theorem step_ne (a : Prime q) (b : x < q) (h : x ≠ 0) (l : 0 < n) (u : n < q) :
    step q x n ≠ 0 := by
  intro g
  obtain ⟨k,rfl⟩ := divides_period a b h g
  rcases casesN k with rfl|⟨k,rfl⟩
  · rw [times0] at l;exact ir _ l
  rw [timesS] at u
  exact nlt (leQ _ _) u

theorem step_injective (a : Prime q) (b : x < q) (h : x ≠ 0)
    (u : i < q) (w : j < q) (e : step q x i = step q x j) : i = j := by
  have v := llt (zle _) b
  have l {i j : N M} (w : j < q) (e : step q x i = step q x j) : j ≤ i := by
    apply (total _ _).resolve_right
    intro z
    obtain ⟨m,rfl⟩ := apart (.inr z)
    have t : 0 < m := (zle _).resolve_left fun k => ir _ (by rwa [←k,p0] at z)
    rw [step_add v] at e
    exact step_ne a b h t (llt (leQ _ _) w)
      (cyc_cancel (step_bound v _ _) (step_bound v _ _) v
        (e.symm.trans (cyc_zero (step_bound v _ _)).symm))
  exact anti (l u e.symm) (l w e)

theorem step_onto (a : Prime q) (b : x < q) (h : x ≠ 0) (u : i < q) :
    ∃ j, j < q ∧ step q x j = i := by
  let T := fun z => ∃ j, j < q ∧ step q x j = z
  have c : Card T q := (segment_card _).map (step_inside q x)
    (fun _ _ p r y => step_injective a b h p r y) (fun _ => Iff.rfl)
  apply Classical.byContradiction
  intro y
  have t : Card (fun z => T z ∨ z = i) (S q) := c.insert y (fun _ => Iff.rfl)
  have l : S q ≤ q :=
    t.subset (segment_card _) (by rintro z (⟨j,_,rfl⟩|rfl);exact step_bound (llt (zle _) b) _ _;exact u)
  exact ir _ (Sle.mp l)

/-- Internal additive maps between prime cycles of distinct orders vanish. -/
theorem distinct_cyclic (a : Prime q) (b : Prime n) (h : n ≠ q) (u : Inside f)
    (v : ∀ i, i < n → f i < q)
    (d : ∀ i j, i < n → j < n → f (cyc n i j) = cyc q (f i) (f j)) (l : i < n) : f i = 0 := by
  have m := llt (zle _) b.1
  have w := llt (zle _) a.1
  have y := d _ _ m m
  rw [cyc_zero m] at y
  have y₀ := cyc_cancel (v _ m) (v _ m) w (y.symm.trans (cyc_zero (v _ m)).symm)
  have t (k : N M) : f (step n i k) = step q (f i) k := by
    apply D.ind (r:=fun k => f (step n i k) = step q (f i) k) _ _ _ k
    · let k := Num.norm (V.root M)
      exact ((FnV.fixed u).call ((FnV.fixed (step_inside n i)).call k)).eq
        ((FnV.fixed (step_inside q (f i))).call k)
    · rw [step_zero m,step_zero w,y₀]
    intro j ih
    rw [step_next l,step_next (v i l),d _ _ (step_bound m _ _) l,ih]
  have z := (t n).symm
  rw [step_full m,y₀] at z
  apply Classical.byContradiction
  intro e
  rcases split_lt n q with g|g
  · exact step_ne a (v _ l) e m g z
  exact b.2 _ (g.resolve_left (Ne.symm h)) ⟨a.1,divides_period a (v _ l) e z⟩

end Edge.Rigid
