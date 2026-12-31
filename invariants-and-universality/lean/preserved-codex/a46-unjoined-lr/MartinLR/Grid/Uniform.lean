import MartinLR.Grid.Weights
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

/-- Zeroing the scores from location i onward. -/
def earlier (f : Fn M) (i j : N M) := if j < i then f j else 0

theorem earlier_in (u : Inside f) (i : N M) : Inside (earlier f i) :=
  graph_exists (Num.cond ((Num.norm (V.root M)).lt (Num.const _))
    ((FnV.fixed u).call (Num.norm (V.root M))) (Num.const _))

theorem early_le (f : Fn M) (i j : N M) : earlier f i j ≤ f j := by
  unfold earlier
  split
  · exact refl _
  exact zle _

theorem early_sum (u : Inside f) (h : i ≤ m) :
    sigma i f ≤ sigma m (earlier f i) := by
  obtain ⟨b,rfl⟩ := apart h
  rw [plus_eq,sum_join (earlier_in u _)]
  exact ll (Or.inl (sigma_eq u (earlier_in u _) (fun j hj =>
    (ite_eq_left hj).symm))) (leP _ _)

/-- The part before the first crossing costs at most x plus one index. -/
theorem after_crossing (u : Inside f) (v : Inside g)
    (cap : ∀ i, i < n → f i ≤ q)
    (h : ∀ i, i < n → x ≤ t*sigma i f → f i ≤ g i) :
    t*sigma n f ≤ t*sigma n g + (x+t*q) := by
  apply D.ind (r:=fun i => i ≤ n → t*sigma i f ≤ t*sigma i g + (x+t*q)) _ _ _ n (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp ((timesD (Num.const _) (sigmaD i (FnV.fixed u))).le
      ((timesD (Num.const _) (sigmaD i (FnV.fixed v))).add (Num.const _)))
  · intro _
    rw [sigma0 u,sigma0 v]
    exact leP _ _
  intro i ih j
  have hi := Sle.mp j
  rw [sigmaS u,sigmaS v,plus_eq,plus_eq,
    show ∀ x y : N M, t*(x+y) = t*x+t*y from fun _ _ => times_add _ _ _,
    show ∀ x y : N M, t*(x+y) = t*x+t*y from fun _ _ => times_add _ _ _]
  rcases total x (t*sigma i f) with s|s
  · have k := mul_lle t (h i hi s)
    have w := ih (le_of_lt hi)
    grind only
  exact ll (add_bound (le_of_lt s) (mul_lle t (cap i hi))) (leQ _ _)

namespace Layout
variable (L : Layout M) (B : Book M)

def credited (f : Fn M) (i j : N M) :=
  if B.trace (cp i j) = earlier f i then B.weight i j else 0

def Fits (q : N M) (f : Fn M) :=
  Inside f ∧ (∀ i, i < L.size → f i ≤ q) ∧
    ∀ i, i < L.size → f i ≤ sigma B.slots (credited B f i)

theorem match_in (u : Inside f) (i : N M) : Inside (credited B f i) := by
  let j := Num.norm (V.root M)
  have a : D (base M) (fun z => B.trace (cp i (asN M z)) = earlier f i) := by
    have v := earlier_in u i
    have e : D (base M) (fun z => ∀ r, B.trace (cp i (asN M z)) r = earlier f i r) := by
      let r := Num.norm (V.last (base M))
      exact D.allN ((B.tr ((Num.const _).cp j.up) r).eq ((FnV.fixed v).call r))
    exact e.congr (fun _ => ⟨fun h => funext h,fun h => congrFun h⟩)
  exact graph_exists (Num.cond a (B.wt (Num.const _) j) (Num.const _))

theorem collect {w : N M} (h : L.Fits B q f)
    (z : Miss (L.Win q t f) n w) (hi : i < L.size)
    (p : 4*(L.size*q) ≤ t*sigma i f) :
    f i ≤ L.charge B q t n i w := by
  have u := earlier_in h.1 i
  have d : L.Failed q t n (earlier f i) w :=
    ⟨⟨fun j hj => ll (early_le _ _ _) (h.2.1 j hj),
      ll p (mul_lle _ (early_sum h.1 (le_of_lt hi)))⟩,
     fun j hj k => z j hj (L.win_mono u h.1 (fun _ _ => early_le _ _ _) k)⟩
  apply ll (h.2.2 i hi)
  have a : Inside (fun j => L.bill B q t n i j w) :=
    graph_exists (L.billD B q t n (Num.const _) (Num.norm (V.root M)) (Num.const _))
  apply sigma_mono (match_in B h.1 i) a
  intro j _
  unfold credited bill
  split
  · next e =>
    rw [e,bit_eq d,←mul_eq _ 1,times_one]
    exact refl _
  exact zle _

/-- One exceptional set, fixed independently of the candidate f. -/
theorem uniform {w : N M} (r : t ≤ 4*L.size) (z : ¬L.Exception B q t n w) :
    ¬Collision L.Shared n w ∧
    ∀ f : Fn M, L.Fits B q f → 12*(L.size*q) < t*sigma L.size f →
      ∃ j, j < n ∧ L.Win q t f (look w j) := by
  refine ⟨fun g => z (Or.inl g),?_⟩
  intro f a d
  apply Classical.byContradiction
  intro b
  have k : Miss (L.Win q t f) n w := fun i hi v => b ⟨i,hi,v⟩
  have u : Inside (fun i => L.charge B q t n i w) :=
    graph_exists (L.chargeD B q t n (Num.norm (V.root M)) (Num.const _))
  have e := after_crossing a.1 u a.2.1 (fun _ hi p => L.collect B a k hi p)
  have v : t*L.debt B q t n w ≤ 4*(L.size*q) :=
    (total _ _).resolve_right (fun h => z (Or.inr h))
  have g := mul_rle r q
  rw [show 4*L.size*q = 4*(L.size*q) by grind] at g
  rw [show 12*(L.size*q) = 4*(L.size*q)+(4*(L.size*q)+4*(L.size*q)) by grind] at d
  exact nlt (ll e (add_bound v (add_bound (refl _) g))) d

theorem exceptional_bound (q0 : 0 < q) (d : 0 < L.depth)
    (h : L.fan*t*t ≤ L.depth) (l : k*t ≤ n)
    (cap : ∀ i, i < L.size → sigma B.slots (B.weight i) ≤ x*q) :
    L.tops * (4 * pow k) * totalWords L.atoms n (fun w => bit (L.Exception B q t n w)) ≤
      (4 * pow k * (n*n) + L.tops * (t*x)) * volume L.atoms n := by
  have m := coll_in L.sharedD n
  have w := pos_in (L.lossD B q t n)
  have e := word_mono (b:=L.atoms) (n:=n) (pos_in (L.exceptionD B q t n))
    (fnPlus m w) (by
      intro r _
      by_cases z : Collision L.Shared n r
      · rw [bit_eq z]
        exact ll (bit_cap _) (leP _ _)
      exact ll (bit_mono (fun h => Or.resolve_left h z)) (leQ _ _))
  rw [word_sum m w] at e
  apply ll (mul_lle _ e)
  have s := add_bound (mul_lle (4*pow k) (L.collisions n))
    (mul_lle L.tops (L.loss_bound B q0 d h l cap))
  rw [show ∀ a b : N M, L.tops * (4 * pow k) * (a+b) =
      4 * pow k * (L.tops * a) + L.tops * (4 * pow k * b) from fun _ _ => by grind]
  exact ll s (Or.inl (by grind))
end Layout

end MartinLR.Grid
