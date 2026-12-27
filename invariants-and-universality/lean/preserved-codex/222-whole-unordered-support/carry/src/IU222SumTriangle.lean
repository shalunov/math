import IU222SquareChange
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {a b c : N M} {F G H : N M → Real M → N M}

theorem gap_major (l : a ≤ plus b c) (v : b ≤ plus a c) : gap a b ≤ c := by
  rcases total a b with h|h
  · rw [gap,ite_eq_left h]
    obtain ⟨i,rfl⟩ := IU821FO.apart h
    rw [cut_plus]; exact (total _ _).resolve_right fun t => nlt v (strictR _ t)
  rw [gap,ite_eq_right (fun e => nlt e h)]
  obtain ⟨i,rfl⟩ := IU821FO.apart (.inr h)
  rw [cut_plus]; exact (total _ _).resolve_right fun t => nlt l (strictR _ t)

theorem gap_covers (a b : N M) : a ≤ plus b (gap a b) ∧ b ≤ plus a (gap a b) := by
  rcases total a b with h|h
  · refine ⟨ll h (leP _ _),?_⟩
    rw [gap,ite_eq_left h]
    obtain ⟨i,rfl⟩ := IU821FO.apart h
    rw [cut_plus]; exact refl _
  refine ⟨?_,ll (.inr h) (leP _ _)⟩
  rw [gap,ite_eq_right (fun e => nlt e h)]
  obtain ⟨i,rfl⟩ := IU821FO.apart (.inr h)
  rw [cut_plus]; exact refl _

theorem gap_triangle (a b c : N M) : gap a b ≤ plus (gap a c) (gap b c) := by
  obtain ⟨u,v⟩ := gap_covers a c
  obtain ⟨s,t⟩ := gap_covers b c
  apply gap_major
  · have e := ll u (monoL _ t)
    rwa [add_assoc,IU823FO.comm (gap b c)] at e
  have e := ll s (monoL _ v)
  rwa [add_assoc] at e

def twice (i : N M) := plus i i

theorem twice_add (a b : N M) : twice (plus a b) = plus (twice a) (twice b) :=
  add_swap _ _ _ _

theorem square_sum (a b : N M) : square (plus a b) ≤ twice (plus (square a) (square b)) := by
  have h := leQ (square (gap a b)) (plus (weighted a b) (weighted a b))
  rw [gap_square] at h
  unfold square twice
  rw [wt_add (plus a b),wt_comm (plus a b) a,wt_comm (plus a b) b,wt_add a,wt_add b,
    wt_comm b a,IU823FO.comm (weighted a b) (weighted b b),add_swap]
  exact monoR _ h

theorem squared_triangle (a b c : N M) :
    square (gap a b) ≤ twice (plus (square (gap a c)) (square (gap b c))) :=
  ll (rectangle (gap_triangle a b c) (gap_triangle a b c)) (square_sum _ _)

theorem sum_triangle (u : Indices M F) (v : Indices M G) (w : Indices M H) (r : Real M)
    (h : ∀ j, F j r ≤ twice (plus (G j r) (H j r))) (n : N M) :
    tally F n r ≤ twice (plus (tally G n r) (tally H n r)) := by
  apply D.ind (r:=fun j => tally F j r ≤ twice (plus (tally G j r) (tally H j r))) _ _ _ n
  · let i := Num.norm (V.root M)
    let g := (tallyD v i (RV.const r)).add (tallyD w i (RV.const r))
    exact (tallyD u i (RV.const _)).le (g.add g)
  · rw [tally_zero u]; exact zle _
  intro i l
  rw [tally_s u,tally_s v,tally_s w,add_swap (tally G i r),twice_add]
  exact sum_mono l (h i)

end IU222FO.Decode
