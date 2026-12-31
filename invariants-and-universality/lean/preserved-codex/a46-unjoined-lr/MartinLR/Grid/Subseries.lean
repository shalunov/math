import MartinLR.Grid.Budget
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 250000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Issue
open Computes
variable {E : Entries M} {X : Real M} {L : Weighted.Table M} {s p : N M}

theorem later (u : Computes (IU823FO.bit X) f) (h : Sound E f)
    (e : read f s k p = cp 1 (cp n d)) (l : s ≤ t) :
    read f t k p = cp 1 (cp n d) := by
  obtain ⟨b,rfl⟩ := apart l
  apply D.ind (r:=fun b => read f (plus s b) k p = cp 1 (cp n d)) _ _ _ b
  · let i := Num.norm (V.root M)
    exact ((FnV.fixed u.1).call (((Num.const s).add i).cp (Num.const _))).eq (Num.const _)
  · rw [p0];exact e
  intro i ih
  rw [ps,h.keep _ _ _ (by rw [ih,active,lo_cp]),ih]

theorem lower (u : Computes (IU823FO.bit X) f) (h : Sound E f)
    (e : read f s k p = cp 1 (cp n d)) (q : a*pow d = b) :
    ∃ t, pow t * a ≤ (2*(S k*S (S k))*b) * issued f n t := by
  let t := s + S (k+p) + factor k d
  have l : s ≤ t := ll (leP _ _) (leP _ _)
  have v : S (k+p) ≤ t := ll (leQ _ _) (leP _ _)
  have w := actual u (llt (leP _ _) (Sle.mp v)) (llt (leQ _ _) (Sle.mp v)) (later u h e l)
    (ll (leQ _ _) (le_of_lt (natLTpow _)))
  refine ⟨t,ll (mul_rle w _) (.inl ?_)⟩
  rw [←q]
  grind

theorem carried (u : Weighted.Semimeasure X L)
    (e : pow s*a ≤ b*L n s) (l : s ≤ t) : pow t*a ≤ b*L n t := by
  have z := u.rise n s t l
  rw [←power_right,←power_right,mul_eq,mul_eq] at z
  apply dropL (pow_pos s)
  rw [show pow s*(pow t*a) = pow s*a*pow t by grind,
    show pow s*(b*L n t) = b*(L n t*pow s) by grind]
  apply ll (mul_rle e _)
  rw [show b*L n s*pow t = b*(L n s*pow t) by grind]
  exact mul_lle b z

/-- Internal finite collection of stages. Each of the nonstandardly
    many leaves can first appear at its own issuance stage. -/
theorem together (u : Weighted.Semimeasure X L) (a : Inside f) (v : Inside g)
    (h : ∀ i, i < m → ∃ t, pow t * f i ≤ b*L (g i) t) :
    ∃ s, ∀ i, i < m → pow s * f i ≤ b*L (g i) s := by
  apply D.ind (r:=fun j => j ≤ m → ∃ s, ∀ i, i < j → pow s*f i ≤ b*L (g i) s)
    _ _ _ m (refl _)
  · let j := Num.norm (V.root M)
    let s := Num.norm (V.last (base M))
    let i := Num.norm (V.last (base M).up)
    apply D.imp (j.le (Num.const _))
    apply D.exN
    apply D.allN
    exact (i.lt j.up.up).imp ((timesD (powD s.up) ((FnV.fixed a).call i)).le
      (timesD (Num.const _) (u.comp.atD ((FnV.fixed v).call i) s.up)))
  · exact fun _ => ⟨0,fun i hi => False.elim (lt0 _ hi)⟩
  intro j ih e
  obtain ⟨s,c⟩ := ih (le_of_lt (Sle.mp e))
  obtain ⟨t,y⟩ := h _ (Sle.mp e)
  refine ⟨s+t,fun i z => ?_⟩
  rcases ltS.mp z with rfl|w
  · exact carried u y (leQ _ _)
  exact carried u (c i w) (leP _ _)

/-- A strictly increasing selection of leaf lengths reindexes a finite
    subseries. The last entry g m acts only as a strict upper bound. -/
theorem subseries (a : Inside f) (v : Inside g) (h : ∀ i, i < m → g i < g (S i)) :
    sigma m (fun i => f (g i)) ≤ sigma (g m) f := by
  apply D.ind (r:=fun k => k ≤ m → sigma k (fun i => f (g i)) ≤ sigma (g k) f)
    _ _ _ m (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp ((sigmaD i (FnV.fixed (fnComp a v))).le
      (sigmaD ((FnV.fixed v).call i) (FnV.fixed a)))
  · intro _;rw [sigma0 (fnComp a v)];exact zle _
  intro i ih b
  refine ll ?_ (Weighted.sigma_grow a (Sle.mpr (h i (Sle.mp b))))
  rw [sigmaS a,sigmaS (fnComp a v),plus_eq,plus_eq]
  exact add_bound (ih (le_of_lt (Sle.mp b))) (refl _)

def FiniteCost (L : Weighted.Table M) (c : Fn M) (C q : N M) :=
  ∀ m s, sigma m (fun n => L n s*c n) ≤ C*pow s*q

theorem price_sum (u : Weighted.Semimeasure X L)
    {v w : Fn M} {C : N M}
    (a : Inside f) (j : Inside g) (b : Inside v) (d : Inside w)
    (l : ∀ i, i < m → g i < g (S i))
    (e : ∀ i, i < m → v i ≤ w (g i))
    (h : ∀ i, i < m → ∃ t, pow t*f i ≤ z*L (g i) t)
    (c : FiniteCost L w C q) :
    sigma m (fun i => f i * v i) ≤ z*C*q := by
  obtain ⟨s,r⟩ := together u a j h
  have w' : Inside (fun n => L n s*w n) := fnProd (u.comp.read ident (kon s)).1 d
  apply dropL (pow_pos s)
  rw [←sum_lmul _ (fnProd a b),show pow s*(z*C*q) = z*(C*pow s*q) by grind]
  refine ll ?_ (mul_lle z (ll (subseries w' j l) (c _ _)))
  rw [←sum_lmul _ (fnComp w' j)]
  apply sigma_mono (fnProd (inside_const _) (fnProd a b))
    (fnProd (inside_const _) (fnComp w' j))
  intro i hi
  rw [show pow s*(f i*v i) = pow s*f i*v i by grind,
      show z*(L (g i) s*w (g i)) = z*L (g i) s*w (g i) by grind]
  exact ll (mul_rle (r i hi) _) (mul_lle _ (e i hi))
end Schedule.Issue

end MartinLR.Grid
