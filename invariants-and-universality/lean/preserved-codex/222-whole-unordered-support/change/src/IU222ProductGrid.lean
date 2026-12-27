import IU222BranchRank
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {F G R V W : N M → N M → Prop} {a b c : N M}

theorem product_up (v : 0 < b) (h : ProductBounds F G R) (f : IsGrid F b)
    (g : IsGrid G b) (r : IsGrid R b) :
    weighted (cutIndex F b) (cutIndex G b) ≤ plus (weighted b (cutIndex R b)) (twice b) := by
  rcases casesN (cutIndex F b) with e|⟨i,e⟩
  · rw [e,wt_zero]; exact zle _
  rcases casesN (cutIndex G b) with d|⟨j,d⟩
  · rw [d,weighted_zero]; exact zle _
  have l := (h i b j b _ b).1 (not_not.mp (f.1.2 i (by rw [e]; exact next _)))
    (not_not.mp (g.1.2 j (by rw [d]; exact next _))) r.1.1
  rw [wt_comm _ b, wt_assoc] at l
  have u : i ≤ b := ll (.inr (next _)) (by rw [← e]; exact f.2)
  have t : S j ≤ b := by rw [← d]; exact g.2
  rw [e,d,wt_s,weighted_s,add_assoc]
  exact sum_mono (cancel_weight v l) (sum_mono u t)

theorem product_down (v : 0 < b) (h : ProductBounds F G R) (f : IsGrid F b)
    (g : IsGrid G b) (r : IsGrid R b) :
    weighted b (cutIndex R b) ≤ plus (weighted (cutIndex F b) (cutIndex G b)) b := by
  rcases casesN (cutIndex R b) with e|⟨i,e⟩
  · rw [e,weighted_zero]; exact zle _
  have l := (h _ b _ b i b).2 f.1.1 g.1.1 (not_not.mp (r.1.2 i (by rw [e]; exact next _)))
  rw [wt_assoc,wt_comm _ b] at l
  rw [e,weighted_s]
  exact monoL _ (cancel_weight v l)

def three (M : Model.{u}) : N M := plus 1 (twice 1)

theorem product_gap (v : 0 < b) (h : ProductBounds F G R) (j : ProductBounds V W R)
    (f : IsGrid F b) (g : IsGrid G b) (r : IsGrid R b) (s : IsGrid V b) (t : IsGrid W b) :
    gap (weighted (cutIndex F b) (cutIndex G b)) (weighted (cutIndex V b) (cutIndex W b)) ≤
      weighted (three M) b := by
  rw [three,wt_left_add,twice_mul,one_mul]
  apply gap_major
  · apply ll (product_up v h f g r)
    rw [← add_assoc]; exact monoL _ (product_down v j s t r)
  apply ll (product_up v j s t r)
  rw [← add_assoc]; exact monoL _ (product_down v h f g r)

theorem posterior_gap (q t α β : N M) (u : b ≤ twice α)
    (h : gap (weighted q β) (weighted α t) ≤ weighted (three M) b) :
    weighted (gap q t) b ≤ twice (plus (weighted q (gap α β)) (weighted (three M) b)) := by
  apply ll (wt_monoR _ u)
  rw [mul_twice,gap_mul,wt_comm t α]
  apply twice_le
  apply gap_major
  · have l := ll (gap_covers (weighted q α) (weighted q β)).1
      (monoL _ (ll (gap_covers _ (weighted α t)).1 (monoR _ h)))
    rw [add_assoc,IU823FO.comm (weighted (three M) b)] at l
    rw [wt_comm q (gap α β),gap_mul,wt_comm α q,wt_comm β q]
    exact l
  have l := ll (ll (gap_covers (weighted q β) (weighted α t)).2 (monoR _ h))
    (monoL _ (gap_covers (weighted q α) (weighted q β)).2)
  rw [add_assoc] at l
  rw [wt_comm q (gap α β),gap_mul,wt_comm α q,wt_comm β q]
  exact l

end IU222FO.Decode
