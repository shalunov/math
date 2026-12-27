import IU885Fibre
/-! Ceiling approximations of rounded cuts using internal initial segments.
The lower certificate loses at most one copy per cell. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open IU822Internal.Fair (Q)
variable {x y z S : M} {a b c d t v : Amount M}

def Tallies (x d S : M) := ∀ j, j ∈ₘ S ↔ j ∈ₘ d ∧ edge x j d

theorem tally (x d : M) : ∃ S, Tallies x d S :=
  separation d (fun j => edge x j d) (by iu884_formula)

theorem tally_cut (p : 0 < d) (u : IU845.UnitCut ωₘ x) (e : Tallies x d.val S)
    (a : Amount M) :
    a.val ∈ₘ S ↔ code (⟨a,d,p⟩ : Price M) ∈ₘ x := by
  rw [e,edge_iff]
  exact and_iff_right_of_imp fun m =>
    (lt_one _).mp (price_small u (t:=⟨a,d,p⟩) m)

theorem tally_upper (p : 0 < d) (u : IU845.UnitCut ωₘ x) (e : Tallies x d.val S)
    (a : Amount M) : ¬ code (⟨a,d,p⟩ : Price M) ∈ₘ x ↔ card S ≤ a := by
  have k := k_nat d.val (nat822.mp d.ok)
  have l := Column.k_subset k (U:=S) (fun j h => ((e _).mp h).1)
  constructor
  · intro n
    rw [←card_nat a]
    refine card_le (k_nat _ (nat822.mp a.ok)) ?_
    intro j hj
    let b : Amount M := ⟨j,nat822.mpr (nat_sub _ (nat822.mp d.ok) j ((e _).mp hj).1)⟩
    have r := (tally_cut p u e b).mp hj
    exact lt_of_not_ge (a:=b) (b:=a) (fun h => n (price_down u r (Q.le_same.mpr h)))
  intro h m
  have q : Sub a.next.val S := by
    intro j hj
    let b : Amount M := ⟨j,nat822.mpr (nat_sub _ (nat822.mp a.next.ok) j hj)⟩
    have hb : b ≤ a := (a.is_next j).mp hj
    exact (tally_cut p u e b).mpr (price_down u m (Q.le_same.mpr hb))
  have g := card_le l q
  rw [card_nat] at g
  exact (not_lt_of_ge (g.trans h)) a.less_next

def Approx (x : M) (p : 0 < d) (a t : Amount M) :=
  ¬code (⟨a,d,p⟩ : Price M) ∈ₘ x ∧
  ∃ b : Amount M, (b = 0 ∨ code (⟨b,d,p⟩ : Price M) ∈ₘ x) ∧ a ≤ b+t

theorem approx_one (p : 0 < d) (u : IU845.UnitCut ωₘ x) (e : Tallies x d.val S) :
    Approx x p (card S) 1 := by
  refine ⟨(tally_upper p u e _).mpr le_rfl,?_⟩
  rcases nat_cases _ (nat822.mp (card S).ok) with h|⟨j,h,r⟩
  · have z : card S = 0 := Num.ext (h.trans
      (IU822Internal.zf_zero_unique (zf822 M) zero (Num.is_zero (zf822 M))))
    exact ⟨0,.inl rfl,z ▸ (0+1 : Amount M).nonneg⟩
  let b : Amount M := ⟨j,nat822.mpr h⟩
  have w : card S = b.next := Num.ext (IU822Internal.zf_succ_unique (zf822 M) r b.is_next)
  refine ⟨b,.inr (Classical.byContradiction fun n =>
    (not_lt_of_ge ((tally_upper p u e _).mp n)) ?_),?_⟩
  · rw [w]
    exact b.less_next
  · rw [w,b.succ_one]

theorem sum_mem {r s : Price M} (e : IU845.CutSum ωₘ x y z)
    (u : IU845.UnitCut ωₘ x) (i : code r ∈ₘ x) (j : code s ∈ₘ y) :
    code (r+s) ∈ₘ z := by
  have l := disjoint_bound e i j
  obtain ⟨q,v,w⟩ := (u.2 _ (u.1 _ i)).mp i
  obtain ⟨t,rfl,_⟩ := frac822 (u.1 _ v)
  rcases e with ⟨a,_⟩|⟨a,_⟩|⟨_,_,_,_,_,_,g⟩
  · exact (a _ i).elim
  · exact (a _ j).elim
  exact (g _).mpr ⟨price_frac l,_,_,_,_,v,j,sum_pair t s,(below_price _ (t+s)).mpr
    ((Q.add_lt_add_iff_right s).mpr ((less_price _ _).mp w))⟩

theorem Approx.add {p : 0 < d} (r : Approx x p a t) (s : Approx y p b v)
    (e : IU845.CutSum ωₘ x y z) (i : IU845.UnitCut ωₘ x) (j : IU845.UnitCut ωₘ y)
    (k : IU845.UnitCut ωₘ z) (ix : Sub x z) (iy : Sub y z) :
    Approx z p (a+b) (t+v) := by
  obtain ⟨f,m,u,h⟩ := r
  obtain ⟨g,n,w,l⟩ := s
  refine ⟨price_sum_bound e i j f g (Q.add_same _ _ p).1,m+n,?_,?_⟩
  · rcases u with rfl|u <;> rcases w with rfl|w
    · exact .inl (zero_add _)
    · rw [zero_add]
      exact .inr (iy _ w)
    · rw [add_zero]
      exact .inr (ix _ u)
    · exact .inr (price_down k (sum_mem e i u w) (Q.add_same _ _ p).2)
  · rw [add_add_add_comm]
    exact add_le_add h l

def Close (x d a t : M) := ¬ edge x a d ∧ ∃ b c, b ∈ₘ ωₘ ∧
  (b = ∅ₘ ∨ edge x b d) ∧ IU845.Add ωₘ b t c ∧ (a ∈ₘ c ∨ a = c)

theorem close_iff (p : 0 < d) : Close x d.val a.val t.val ↔ Approx x p a t := by
  have z : (0 : Amount M).val = ∅ₘ :=
    IU822Internal.zf_zero_unique (zf822 M) (Num.is_zero (zf822 M)) zero
  constructor
  · rintro ⟨f,b,c,h,v,r,l⟩
    let m : Amount M := ⟨b,nat822.mpr h⟩
    have g := (add_at (a:=m) (b:=t)).mp r
    refine ⟨fun e => f (edge_iff.mpr e),m,v.imp (fun e => Num.ext (e.trans z.symm))
      (fun e => edge_iff.mp e),?_⟩
    subst c
    exact l
  · rintro ⟨f,b,v,l⟩
    exact ⟨fun e => f (edge_iff.mp e),b.val,(b+t).val,nat822.mp b.ok,
      v.imp (fun (e : b = 0) => (congrArg Num.val e).trans z) (fun e => edge_iff.mpr e),add_at.mpr rfl,l⟩

