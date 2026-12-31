import MartinLR.Transfer.AffineCost

/-! At a fixed input the inverse-image cost in the sign stream is d.
A fine mesh leaves an additive endpoint allowance per coarse output
cell. It is removed by the discreteness of the coarse counts. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open Counting RR.Internal.Cubical
open RR.Internal.Listing.Lottery (copies_card pile)
namespace Affine
variable {n m i j d a b c t w h z r : N M}
  {P Q : Real M → Prop} {x y s : Real M} {I J : Γ → N M}

def Unclipped (d : N M) (s x y : Real M) :=
  ∀ n, Bracket d (rank s n) (rank x n) (rank y n)

theorem unclipped {u : Real M} (g : Clip d s x y) (v : MartinLof u y) : Unclipped d s x y := by
  obtain ⟨i,l⟩ := BitOrder.lower_late v
  obtain ⟨j,t⟩ := BitOrder.upper_late v
  intro n
  let k := plus n (plus i j)
  exact smaller (leP n (plus i j))
    ⟨(g k).1 (l k (ll (leP _ _) (leQ _ _))),(g k).2 (t k (ll (leQ _ _) (leQ _ _)))⟩

def windowCost (d t : N M) := d*t+d+1+1+1
def Offset (d t x y w r : N M) := (d+1)*x+r = d*t*y+w+(d*t+1)

theorem offset_exists (l : d*t*b+w ≤ (d+1)*(a+1)) (u : (d+1)*a ≤ d*t*(b+1)+w+1) :
    ∃ r, r < windowCost d t ∧ Offset d t a b w r := by
  have z : (d+1)*a ≤ d*t*b+w+(d*t+1) := by
    rw [show d*t*b+w+(d*t+1)=d*t*(b+1)+w+1 by grind]
    exact u
  obtain ⟨r,e⟩ := apart z
  rw [plus_eq] at e
  refine ⟨r,?_,e.symm⟩
  unfold windowCost
  rw [show (d+1)*(a+1)=(d+1)*a+d+1 by grind] at l
  have g : 0<(1:N M) := next _
  grind

theorem offsets (v : Unclipped d s x y) (n k : N M) :
    ∃ r, r < windowCost d (pow k) ∧
      Offset d (pow k) (rank x (plus n k)) (rank y n) (rank s (plus n k)) r := by
  have h := v (plus n k)
  have e (a : N M) : d*pow k*a = d*stretch a k := by
    rw [show d*pow k*a = d*(pow k*a) by grind,←mul_eq,←mul_eq,times_pow]
    rfl
  apply offset_exists
  · rw [e]
    exact ll (monoL _ (monotone _ (rankLower _ _ _))) h.1
  rw [e]
  exact ll h.2 (monoL _ (monoL _ (monotone _ (rank_high _ _ _))))

def Entry (P : Real M → Prop) (d t a n z u : N M) :=
  lo u < windowCost d t ∧ ticks P n (hi u) ∧ Offset d t a (hi u) z (lo u)

theorem entryD (q : Region M P) (d t a n : N M) : SeqDef M (Entry P d t a n) := by
  intro Γ A I J z u
  exact (u.lo.lt (Num.const _)).and ((ticksL q n u.hi).and
    (((Num.const _).add u.lo).eq (((timesD (Num.const _) u.hi).add z).add (Num.const _))))

theorem fine (p : Region M P) (q : Region M Q) (n k : N M)
    (test : ∀ s, Q s → ∃ y, P y ∧ Unclipped d s x y) :
    size Q (plus n k) ≤ windowCost d (pow k) * size P n := by
  let t := pow k
  let c := windowCost d t
  let R := Entry P d t (rank x (plus n k)) n
  let f := fun z => minim (R z)
  have e : SeqDef M R := entryD p d t (rank x (plus n k)) n
  have b : Inside f := graph_exists
    (minD (P:=fun x => R (asN M x)) (e (Num.norm (V.root M)).up (Num.norm (V.last _))))
  have ok (z) (v : ticks Q (plus n k) z) : R z (f z) := by
    apply (min_spec (P:=R z) (fun u => e (Num.const _) u) ?_).1
    obtain ⟨s,g,rfl⟩ := v
    obtain ⟨y,h,u⟩ := test _ g
    obtain ⟨r,l,a⟩ := offsets u n k
    exact ⟨cp r (rank y n),by simp only [R,Entry,lo_cp,hi_cp];exact ⟨l,⟨y,h,rfl⟩,a⟩⟩
  have tgt : Card (pile c (fun _ => ticks P n)) (windowCost d (pow k) * size P n) := by
    rw [←mul_eq,times_comm]
    exact copies_card (ticksL p _) (ticksC p _) _
  apply (ticksC q _).le tgt b
  · exact fun z v => ⟨_,_,(ok z v).1,(ok z v).2.1,
      (RR.Internal.Listing.Lottery.Shift.full_pair _).symm⟩
  intro u v a g l
  have e := (ok _ a).2.2
  rw [l] at e
  have h := e.symm.trans (ok _ g).2.2
  have transform (z x y : N M) : z+x+y=(y+z)+x := by grind
  rw [transform,transform (d*t*hi (f v)) v] at h
  exact cancel h

theorem exact_count (p : Region M P) (q : Region M Q) (l : Local n Q)
    (test : ∀ s, Q s → ∃ y, P y ∧ Unclipped d s x y) :
    size Q n ≤ d*size P n := by
  apply (total _ _).resolve_right
  intro h
  let k := (d+1+1+1)*size P n
  have e := fine p q n k test
  have w := stretch_mono k (Sle.mpr h)
  rw [size_scale q l] at e
  have z := ll w e
  rw [succ_add,←plus_eq,stretch_add,show stretch (1:N M) k=pow k from rfl] at z
  have eq : windowCost d (pow k)*size P n = stretch (d*size P n) k+k := by
    rw [show stretch (d*size P n) k=pow k*(d*size P n) from (times_pow _ _).symm]
    unfold windowCost
    change _ = pow k*(d*size P n)+(d+1+1+1)*size P n
    grind
  rw [eq] at z
  exact nlt (drop_add z) (depth_large _)

/-- On the unclipped part of the scalar graph the output-density
factor is at most 2^j, even at dyadic boundary points. -/
theorem fixed_input (p : Region M P) (q : Region M Q) (a : Local m P) (b : Local n Q)
    (price : Thin P (plus h j))
    (test : ∀ s, Q s → ∃ y, P y ∧ Unclipped (pow j) s x y) :
    Thin Q h := by
  have e := b.upward (leQ m n)
  have z := exact_count p q e test
  apply RR.Internal.Reading.clopen_thin q e
  apply ll (stretch_mono _ z)
  rw [←mul_eq,times_pow,←stretch_assoc,comm j h]
  exact RR.Internal.Listing.Lottery.Shift.clopen_price p (a.upward (leP m n)) price

end Affine
end MartinLR.Transfer
