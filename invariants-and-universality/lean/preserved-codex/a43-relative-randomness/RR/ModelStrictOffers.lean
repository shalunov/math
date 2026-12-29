import RR.ModelReadCuts
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Representation
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {R : Real M} {a : Frame M} {T : Tower a} {i j k n p q : N M}

theorem stretch_one_more (x p : N M) :
    stretch (S x) p = plus (stretch x p) (pow p) := by
  rw [pow,← stretch_add,show (1 : N M) = S 0 from rfl,ps,p0]

theorem doubled_gap (x y p : N M) (h : x < y) :
    plus (stretch x (S p)) (pow p) < stretch y (S p) := by
  have t : pow p < pow (S p) := by
    rw [pow_step,ev]
    simpa only [p0] using strictR (pow p) (pow_pos p)
  have v := stretch_mono (S p) (Sle.mpr h)
  rw [stretch_one_more] at v
  exact tll (strictR _ t) v

/-- One unit of uncertainty in the lower offer can be absorbed by
rescaling a strict comparison. The precision depends on the full
internal exponent of the signed coordinate. -/
theorem lower_offer (u : Good a R) {x y : N M}
    (w : stretch x n < plus (stretch (cut T R n i) p) (stretch y n)) :
    ∃ m k, (k = 0 ∨ (k < pow m ∧ Edge T R m i k 1)) ∧
      stretch x m < plus (stretch k p) (stretch y m) := by
  let m := plus n (S p)
  have t := doubled_gap _ _ p w
  rw [stretch_add,stretch_swap (cut _ _ _ _),← stretch_assoc x,← stretch_assoc y] at t
  have l := (cut_scale u T n i (S p)).1
  rcases casesN (stretch (cut T R n i) (S p)) with e|⟨k,e⟩
  · rw [e] at t
    exact ⟨m,0,.inl rfl,llt (leP _ _) t⟩
  rw [e] at l t
  have v := Sle.mp l
  refine ⟨m,k,.inr ⟨tll v (cut_bound _ _ _ _),below_cut u v⟩,?_⟩
  rw [stretch_one_more,add_assoc,comm (pow p),← add_assoc] at t
  exact (split_lt _ _).resolve_right (fun r => nlt (monoL (pow p) r) t)

def testOffer (i n k : N M) :=
  if sign i = 0 then
    stretch (lo (hi (hi i))) n < plus (stretch k (Chart.exponent i)) (stretch (lo (hi i)) n)
  else
    plus (stretch (S k) (Chart.exponent i)) (stretch (lo (hi (hi i))) n) < stretch (lo (hi i)) n

def offer (T : Tower a) (R : Real M) (i n k : N M) :=
  if sign i = 0 then k = 0 ∨ (k < pow n ∧ Edge T R n (lo i) k 1)
  else k = pow n ∨ Edge T R n (lo i) k 0

theorem strict_offers (u : Good a R) (T : Tower a) (i : N M) :
    bit (record (points T R)) i = 1 ↔ ∃ n k, testOffer i n k ∧ offer T R i n k := by
  rw [recorded (points_inside T R)]
  by_cases b : sign i = 0
  · simp only [testOffer,offer,debt,credit,points,lo_cp,hi_cp,b,ite_true,zp]
    constructor
    · rintro ⟨n,w⟩
      obtain ⟨m,k,h,t⟩ := lower_offer u w
      exact ⟨m,k,t,h⟩
    rintro ⟨n,k,t,h⟩
    have l : k ≤ cut T R n (lo i) := by
      rcases h with rfl|⟨v,e⟩
      · exact zle _
      exact le_cut u v e
    exact ⟨n,tll t (monoL _ (stretch_mono _ l))⟩
  simp only [testOffer,offer,debt,credit,points,lo_cp,hi_cp,b,ite_false,zp]
  constructor
  · rintro ⟨n,t⟩
    exact ⟨n,_,t,(cut_spec _ _ _ _).1⟩
  rintro ⟨n,k,t,h⟩
  exact ⟨n,llt (monoL _ (stretch_mono _ (monoS (cut_le h)))) t⟩

end RR.Internal.Representation
