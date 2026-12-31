import MartinLR.Weighted.Averaged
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
variable {C l : N M} {F : N M → Real M → N M} {G : Fn M} {D : Real M}

def excess (F : N M → Real M → N M) (C t : N M) (r : Real M) :=
  stretch C t < F t r
theorem excessD (f : Scalar F) (C : N M) : ChoiceDef M (excess F C) :=
  fun i r => (stretchD (Num.const _) i).lt (f i r)
theorem excessL (f : ∀ i, Window i (F i)) (C t : N M) : Local t (excess F C t) := by
  intro a b u h
  unfold excess
  rwa [←f t a b u]

theorem markov (f : Scalar F) (w : ∀ i, Window i (F i))
    (b : ∀ t, integral t (F t) ≤ stretch C (ev t)) (l t : N M) :
    Thin (excess F (pow (plus C l)) t) l := by
  let p := pow (plus C l)
  let E := excess F p t
  have d : Region M E := fun r => excessD f _ (Num.const _) r
  have e : Local t E := excessL w p t
  have a := integral_mono (F:=fun x => times (stretch p t) (ind E x))
    (fun r => timesD (Num.const _) (indM d r)) (f.row t) t (by
      intro x
      unfold ind
      split
      · rename_i u
        rw [times_one]
        exact le_of_lt u
      rw [times_zero]
      exact zle _)
  rw [integral_times (indM d),integral_ind d e,times_shift,show p = pow (plus C l) from rfl,
    power_left,stretch_assoc,stretch_swap (size E t) C l] at a
  have u := ll a (b t)
  rw [ev,stretch_assoc C t t] at u
  have h := ll (cancel_stretch u) (stretch_mono t (le_of_lt (Cubical.depth_large C)))
  rw [scaled_pow] at h
  exact Reading.clopen_thin d e (cancel_stretch h)

theorem ae_bound (f : Scalar F) (w : ∀ i, Window i (F i))
    (m : ∀ x s t, s ≤ t → stretch (F s x) t ≤ stretch (F t x) s)
    (b : ∀ t, integral t (F t) ≤ stretch C (ev t)) (l : N M) :
    Thin (fun x => ¬ ∃ k, ∀ t, F t x ≤ stretch k t) l := by
  let p := pow (plus C l)
  have h : nested (excess F p) := by
    intro i j r x e
    have a := tll (stretch_lt j e) (m x i j r)
    rw [stretch_swap p] at a
    exact (total _ _).resolve_left (fun v => nlt (stretch_mono i v) a)
  apply (union_price (excessD f p) h
    (fun n x e => ⟨n,fun y v => excessL w p n x y v e⟩) (markov f w b l)).sub
  intro x e
  apply Classical.byContradiction
  intro k
  exact e ⟨p,fun t => (total _ _).resolve_right (fun y => k ⟨t,y⟩)⟩

def diagonal (X D : Real M) (G : Fn M) (t : N M) (r : Real M) :=
  sigma t (cost (universal (join X r)) D G t)

theorem diagonalD (X D : Real M) (g : Inside G) : Scalar (diagonal X D G) := by
  intro Γ A i r u v
  let j := Num.norm (V.last A)
  exact sigmaD (F:=fun z => cost (universal (join X (r z))) D G (i z)) u
    (timesD (((FnV.fixed g).call j).look (cylD (RV.const _) j)) (joinUniD X v.up j u.up))

theorem diagonalL (X D : Real M) (g : Inside G) (t : N M) : Window t (diagonal X D G t) := by
  intro x y h
  apply sigma_eq ((uniPC (join X x)).costIn g _ _) ((uniPC (join X y)).costIn g _ _)
  intro i _
  unfold cost
  rw [show universal (join X x) i t = universal (join X y) i t from joinWindow _ _ _ x y h]

theorem grow_cost {L : Table M} (u : Semimeasure X L) (D : Real M) (g : Inside G)
    (h : n ≤ m) (e : s ≤ t) :
    stretch (sigma n (cost L D G s)) t ≤ stretch (sigma m (cost L D G t)) s := by
  apply ll _ (stretch_mono s (sigma_grow (u.comp.costIn g D t) h))
  rw [←sigma_scale _ (u.comp.costIn g D _),←sigma_scale _ (u.comp.costIn g D _)]
  apply sigma_mono (scale_inside _ (u.comp.costIn g D _)) (scale_inside _ (u.comp.costIn g D _))
  intro i _
  unfold cost
  rw [times_comm,times_comm (look _ _) (L _ _),←times_shift,←times_shift,times_comm,
    times_comm (stretch (L _ _) _)]
  exact left_mono _ (u.rise _ _ _ e)

theorem diagonal_bound (g : Inside G) (b : Summable (averaged X) D G C) (t : N M) :
    integral t (diagonal X D G t) ≤ stretch C (ev t) := by
  let f := fun n r => cost (universal (join X r)) D G t n
  have d : Scalar f := fun n r => timesD (((FnV.fixed g).call n).look (cylD (RV.const _) n))
    (joinUniD X r n (Num.const _))
  change integral t (partialSum f t) ≤ _
  rw [integral_sum d]
  have e : (fun n => integral t (f n)) = cost (averaged X) D G (ev t) := by
    funext n
    unfold cost
    rw [avg_even]
    exact integral_times (Scalar.row (weight_scalar X t) n) _ _
  rw [e]
  exact b _ _

/-- The exceptional fresh tapes have arbitrarily small model outer measure.
The order and the ranked word stream remain fixed when varying the tape. -/
theorem fresh (g : Inside G) (a : FiniteCost X D G) (l : N M) :
    Thin (fun t => ¬ FiniteCost (join X t) D G) l := by
  obtain ⟨C,b⟩ := a
  obtain ⟨k,r⟩ := domination (averaged_semi X) (TLe.refl X)
  have h := cheaper (averaged_semi X) (uni_semi X) g r b
  apply (ae_bound (diagonalD X D g) (diagonalL X D g)
    (fun x _ _ u => grow_cost (uni_semi (join X x)) D g u u) (diagonal_bound g h) l).sub
  rintro x u ⟨p,q⟩
  apply u
  refine ⟨p,fun n s => ?_⟩
  have z := ll (grow_cost (uni_semi (join X x)) D g (leP n s) (leQ n s))
    (stretch_mono s (q (plus n s)))
  rw [stretch_swap p] at z
  exact cancel_stretch z

end MartinLR.Weighted
