import IU222ScaleBound
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {a b c d : N M} {P : Real M → Prop} {X Y Z : Real M → Real M}
    {F G : N M → Real M → N M}

theorem grid_side {u v U V : N M} (h : u ≤ plus U c) (k : V ≤ plus v b) :
    u ≤ plus v (plus (gap U V) (plus b c)) := by
  have e := ll h (monoL _ (ll (gap_covers U V).1 (monoL _ k)))
  rwa [add_assoc v,IU823FO.comm b,add_assoc v,add_assoc] at e

theorem grid_gap {u v U V : N M} (h : u ≤ plus U c) (k : V ≤ plus v b)
    (i : v ≤ plus V c) (j : U ≤ plus u b) (l : b ≤ c) :
    gap u v ≤ plus (gap U V) (twice c) := by
  apply gap_major
  · exact ll (grid_side h k) (monoR _ (monoR _ (monoL _ l)))
  exact ll (ll i (monoL _ (ll (gap_covers U V).2 (monoL _ j)))) (by
    rw [add_assoc u,IU823FO.comm b,add_assoc u,add_assoc]; exact monoR _ (monoR _ (monoL _ l)))

theorem score_scale (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (z : SignalD M Z) (o d j u : N M) (r : Real M) (l : 0 < b) (v : b ≤ c) :
    weighted (scoreGap P X Y Z o d b j u r) (square c) ≤
    plus (weighted (scoreGap P X Y Z o d c j u r) (twice (square b)))
      (weighted (eight M) (square c)) := by
  let t := digitQuery o d j u
  let w := baseAt o d j
  have h := grid_gap (grid_cross p x y (digitTests x) t w r (tll l v) b)
    (grid_cross p x z (digitTests x) t w r l c)
    (grid_cross p x z (digitTests x) t w r (tll l v) b)
    (grid_cross p x y (digitTests x) t w r l c) v
  rw [← gap_mul,← gap_mul] at h
  have g : square _ ≤ _ := ll (rectangle h h) (square_sum _ _)
  rw [square_mul,square_mul,square_twice,twice_add] at g
  rw [mul_twice,eight,four,twice_mul,twice_mul,twice_mul,one_mul]
  exact g

theorem tally_scale (u : Indices M F) (v : Indices M G) (n : N M) (r : Real M)
    (h : ∀ j, j < n → weighted (F j r) a ≤ plus (weighted (G j r) b) c) :
    weighted (tally F n r) a ≤ plus (weighted (tally G n r) b) (weighted n c) := by
  refine D.ind (r:=fun j => j ≤ n →
    weighted (tally F j r) a ≤ plus (weighted (tally G j r) b) (weighted j c))
    ?_ ?_ ?_ n (refl _)
  · let j := Num.norm (V.root M)
    exact (j.le (Num.const _)).imp ((weightedD (tallyD u j (RV.const _)) (Num.const _)).le
      ((weightedD (tallyD v j (RV.const _)) (Num.const _)).add (weightedD j (Num.const _))))
  · intro _
    rw [tally_zero u,wt_zero]; exact zle _
  intro j e l
  rw [tally_s u,tally_s v,wt_left_add,wt_left_add,wt_s,add_swap (weighted (tally G j r) b)]
  exact sum_mono (e (ll (.inr (next _)) l)) (h j (Sle.mp l))

end IU222FO.Decode
