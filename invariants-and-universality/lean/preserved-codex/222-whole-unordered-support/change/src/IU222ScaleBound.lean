import IU222CommonDistance
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {a b c d : N M}

theorem cancel_weight (l : 0 < c) (h : weighted c a ≤ weighted c b) : a ≤ b :=
  (total _ _).resolve_right fun e => nlt h (wt_strict l e)

theorem cancel_right (l : 0 < c) (h : weighted a c ≤ weighted b c) : a ≤ b :=
  cancel_weight l (by rwa [wt_comm c a, wt_comm c b])

theorem wt_left_add (a b c : N M) :
    weighted (plus a b) c = plus (weighted a c) (weighted b c) := by
  rw [wt_comm,wt_add,wt_comm c a,wt_comm c b]

theorem gap_mul (a b c : N M) :
    weighted (gap a b) c = gap (weighted a c) (weighted b c) := by
  rcases total a b with l|l
  · obtain ⟨i,rfl⟩ := IU821FO.apart l
    rw [wt_left_add,gap,ite_eq_left (leP _ _),cut_plus,gap,ite_eq_left (leP _ _),cut_plus]
  obtain ⟨i,rfl⟩ := IU821FO.apart (.inr l)
  have g (x y : N M) : gap (plus x y) x = y := by
    rcases zle y with e|e
    · rw [← e,p0,gap,ite_eq_left (refl _)]
      exact (by simpa only [p0] using cut_plus x 0)
    have t := strictR x e
    rw [p0] at t
    rw [gap,ite_eq_right (fun u => nlt u t),cut_plus]
  rw [wt_left_add,g,g]

theorem square_mul (a b : N M) :
    square (weighted a b) = weighted (square a) (square b) := by
  unfold square
  rw [← wt_assoc,wt_swap a b a,wt_assoc]

theorem square_twice (a : N M) : square (twice a) = twice (twice (square a)) := by
  unfold twice square
  rw [wt_left_add,wt_add]

theorem twice_mul (a b : N M) : weighted (twice a) b = twice (weighted a b) :=
  wt_left_add _ _ _

theorem twice_le (l : a ≤ b) : twice a ≤ twice b := sum_mono l l

theorem mul_twice (a b : N M) : weighted a (twice b) = twice (weighted a b) :=
  wt_add _ _ _

theorem one_mul (a : N M) : weighted 1 a = a := by rw [wt_comm,wt_one]

def four (M : Model.{u}) : N M := twice (twice 1)
def eight (M : Model.{u}) : N M := twice (four M)

theorem grid_cross {P : Real M → Prop} {X Y : Real M → Real M}
    {T : N M → Real M → Prop} (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (i j : N M) (r : Real M) (l : 0 < c) (b : N M) :
    weighted (rankAt P X Y T i b j r) c ≤ plus (weighted (rankAt P X Y T i c j r) b) c := by
  rcases casesN (rankAt P X Y T i b j r) with h|⟨a,h⟩
  · rw [h,wt_zero]; exact zle _
  rw [h,wt_s]
  apply monoL
  have e := not_not.mp ((rank_spec p x y t i b j r).1.2 a (by rw [h]; exact next _))
  exact (total _ _).resolve_right fun f =>
    (rank_spec p x y t i c j r).1.1 (above_down e l (.inr f))

end IU222FO.Decode
