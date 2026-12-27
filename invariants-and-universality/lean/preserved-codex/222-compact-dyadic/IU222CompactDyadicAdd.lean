import IU222CompactDyadicCut

/-! Exact arithmetic at every internal dyadic precision. A disjoint compact
union's floor equals the sum of the floors, up to one unit of that precision. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU222FO.DigitPredictor
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 7000

theorem lower_at_earlier {P : Real M → Prop} (p : Region M P) {n m k b : N M}
    (le : n ≤ m) (u : stretch b m ≤ stretch (size P m) k) :
    stretch b n ≤ stretch (size P n) k := by
  obtain ⟨d,rfl⟩ := apart le
  rw [stretch_assoc] at u
  exact cancel_stretch (ll u (normalized_hit_refines p n k d))

theorem lower_at_most_floor {P : Real M → Prop} (p : Region M P) {k b : N M}
    (h : GuaranteedLower P k b) : b ≤ floorAt P k :=
  (total _ _).resolve_right fun g => (floor_spec p k).2 (lower_monotone h (Sle.mpr g))

theorem floor_add_of_eventual_counts {P Q U : Real M → Prop}
    (p : Region M P) (q : Region M Q) (u : Region M U)
    (H : N M) (c : ∀ n, H ≤ n → size U n = plus (size P n) (size Q n)) (k : N M) :
    let b := plus (floorAt P k) (floorAt Q k)
    b ≤ floorAt U k ∧ floorAt U k ≤ S b := by
  let a := floorAt P k
  let b := floorAt Q k
  have fa := floor_spec p k
  have fb := floor_spec q k
  have fc := floor_spec u k
  have low : GuaranteedLower U k (plus a b) := by
    intro n
    apply lower_at_earlier u (m:=plus n H) (leP _ _)
    rw [c _ (leQ _ _),stretch_add,stretch_add]
    exact sum_mono (fa.1 _) (fb.1 _)
  have up : StrictUpper U k (S (S (plus a b))) := by
    obtain ⟨i,hi⟩ := (strictUpper_iff_not_lower _ _ _).mpr fa.2
    obtain ⟨j,hj⟩ := (strictUpper_iff_not_lower _ _ _).mpr fb.2
    let n := plus H (plus i j)
    have ca := upper_at_later p (m:=n) (ll (leP i j) (leQ H (plus i j))) hi
    have cb := upper_at_later q (m:=n) (ll (leQ i j) (leQ H (plus i j))) hj
    have e : plus (S a) (S b) = S (S (plus a b)) := by rw [ps,comm (S a) b,ps,comm b a]
    refine ⟨n,?_⟩
    rw [← e,c n (leP _ _),stretch_add,stretch_add]
    exact tll (strictR _ cb) (monoL _ (le_of_lt ca))
  refine ⟨lower_at_most_floor u low,(total _ _).resolve_right ?_⟩
  intro e
  exact (strictUpper_iff_not_lower _ _ _).mp up (lower_monotone fc.1 (Sle.mpr e))

theorem compact_floors_add (W V : Real M) (j k h : N M)
    (dis : ∀ x, ¬OpenAt W j x → ¬OpenAt V k x → False) :
    let P := fun x => ¬OpenAt W j x
    let Q := fun x => ¬OpenAt V k x
    let b := plus (floorAt P h) (floorAt Q h)
    b ≤ floorAt (fun x => P x ∨ Q x) h ∧ floorAt (fun x => P x ∨ Q x) h ≤ S b := by
  obtain ⟨n,c⟩ := compact_counts_add W V j k dis
  exact floor_add_of_eventual_counts (fun x => (openR W j x).neg) (fun x => (openR V k x).neg)
    (fun x => (openR W j x).neg.or (openR V k x).neg) n c h

end IU222FO.DigitPredictor
