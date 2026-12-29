import RR.ModelDyadicSquare
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Joint Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {a b x y n k r d m : N M} {f g h e : Fn M}

def distance (a b : N M) := plus (cut a b) (cut b a)

theorem distance_symm (a b : N M) : distance a b = distance b a := comm _ _

theorem to_distance (a b : N M) : a ≤ plus b (distance a b) :=
  ll (cut_covers a b) (monoR _ (leP _ _))

theorem dist_in (a : Inside f) (b : Inside g) : Inside (fun i => distance (f i) (g i)) := by
  let i := Num.norm (V.root M)
  have u := (FnV.fixed a).call i
  have v := (FnV.fixed b).call i
  exact graph_exists ((u.cut v).add (v.cut u))

theorem sq_in (a : Inside f) : Inside (fun i => square (f i)) := by
  have u := (FnV.fixed a).call (Num.norm (V.root M))
  exact graph_exists (timesD u u)

theorem sum_allowance (a : Inside f) (b : Inside g) (c : Inside e) (u : Inside h)
    (y : ∀ i, i < n → f i ≤ plus (g i) (plus (e i) (h i))) :
    accum f n ≤ plus (accum g n) (plus (accum e n) (accum h n)) := by
  apply D.ind (r:=fun i => i ≤ n →
    accum f i ≤ plus (accum g i) (plus (accum e i) (accum h i))) _ _ _ n (refl _)
  · let t := Num.norm (V.root M)
    exact (t.le (Num.const _)).imp ((accumD a t).le
      ((accumD b t).add ((accumD c t).add (accumD u t))))
  · intro _
    rw [accum_zero a,accum_zero b,accum_zero c,accum_zero u,p0,p0]
    exact refl _
  intro i z l
  rw [accum_s a,accum_s b,accum_s c,accum_s u,add_swap (accum e i),add_swap (accum g i)]
  exact sum_mono (z (ll (.inr (next _)) l)) (y _ (Sle.mp l))

theorem integrated_cross (u : Inside h) (d n k : N M) :
    stretch (stretch (accum h n) (S k)) d ≤
      plus (stretch (stretch n d) d) (stretch (accum (fun i => square (h i)) n) (ev k)) := by
  have w := sq_in u
  apply D.ind (r:=fun n => stretch (stretch (accum h n) (S k)) d ≤
    plus (stretch (stretch n d) d) (stretch (accum (fun i => square (h i)) n) (ev k))) _ _ _ n
  · let t := Num.norm (V.root M)
    exact (stretchD (stretchD (accumD u t) (Num.const _)) (Num.const _)).le
      ((stretchD (stretchD t (Num.const _)) (Num.const _)).add
        (stretchD (accumD w t) (Num.const _)))
  · simp only [accum_zero u,accum_zero w,zero_stretch,p0]
    exact refl _
  intro i l
  rw [accum_s u,accum_s w,stretch_add,stretch_add,stretch_add,
    show S i = plus i 1 by rw [show (1:N M) = S 0 from rfl,ps,p0],stretch_add,stretch_add,
    add_swap (stretch (stretch i d) d)]
  exact sum_mono l (cross _ _ _)

theorem l1_of_l2 (u : Inside h)
    (z : stretch (accum (fun i => square (h i)) n) (ev k) ≤ stretch (stretch n d) d) :
    stretch (accum h n) k ≤ stretch n d := by
  have t := ll (integrated_cross u d n k) (monoR _ z)
  rw [stretch_s,← stretch_add (stretch n d)] at t
  have s := cancel_stretch t
  exact (total _ _).resolve_right fun b => nlt s (tll (strictR _ b) (monoL _ (.inr b)))

/-- An arbitrary clopen approximation, with disagreement count e and
absolute signed coefficient h in each outside row, supplies the desired
correlation estimate. All counts are raw integers, with 2^d points
per row. Neither the row count nor the mesh needs to be standard. -/
theorem decorrelate (a : Inside f) (b : Inside g) (c : Inside e) (u : Inside h)
    (y : ∀ i, i < n → f i ≤ plus (g i) (plus (e i) (h i)))
    (error : stretch (accum e n) (S r) ≤ stretch n d)
    (law : stretch (accum (fun i => square (h i)) n) (ev (S r)) ≤ stretch (stretch n d) d) :
    stretch (accum f n) r ≤ plus (stretch (accum g n) r) (stretch n d) := by
  have l := sum_mono error (l1_of_l2 u law)
  rw [← stretch_add,stretch_s] at l
  have v : stretch (plus (accum e n) (accum h n)) r ≤ stretch n d :=
    (total _ _).resolve_right fun t => nlt l (tll (strictR _ t) (monoL _ (.inr t)))
  apply ll (stretch_mono r (sum_allowance a b c u y))
  rw [stretch_add]
  exact monoR _ v

end RR.Internal.Rounding
