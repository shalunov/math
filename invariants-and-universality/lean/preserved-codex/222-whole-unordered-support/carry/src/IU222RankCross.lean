import IU222PosteriorRanks
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P Q : Real M → Prop} {X Y : Real M → Real M} {T : N M → Real M → Prop}
variable {i b j k : N M}

def square (a : N M) := weighted a a
def squareCost (A : Real M → N M) (b : N M) :=
  layers (fun r => square (A r)) (square b)
def crossCost (A B : Real M → N M) (b : N M) :=
  layers (fun r => weighted (A r) (B r)) (square b)

theorem rectangle {a c : N M} (u : a ≤ b) (v : c ≤ b) : weighted a c ≤ square b :=
  ll (wt_monoL _ u) (wt_monoR _ v)

theorem later_rank (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (i b k : N M) (q : Region M Q) (h : AtDepth P X Y k Q)
    {A : Real M → N M} (u : IndexD M A) {a : N M} (v : a ≤ b) (l : ∀ r, Q r → A r = a) :
    Under (timesCost a (timesCost b (testCost (T i) Q)))
      (crossCost A (rankAt P X Y T i b k) b Q) := by
  let B := rankAt P X Y T i b k
  have m : IndexD M B := fun r => rankD p x y t i b (Num.const _) r
  have d : Region M (T i) := fun r => t (Num.const _) r
  have c : IndexD M (fun r => weighted (A r) (B r)) := fun r => weightedD (u r) (m r)
  apply charge_partition (multiply_ad (multiply_ad (test_ad ad d) b) a)
    (layers_ad ad c (square b)) q m (fun r _ => (rank_spec p x y t i b k r).2)
  intro z s
  let R := fun r => Q r ∧ B r = z
  have g : Region M R := fun r => (q r).and ((m r).eq (Num.const _))
  have e : AtDepth P X Y k R :=
    ⟨fun r u => h.1 _ u.1,fun r s u v w l => and_congr (h.2 _ _ u v w l)
      (by unfold B; rw [rank_fixed w l])⟩
  have o := (rank_upper ad p x y t g e (i:=i) (a:=z) (b:=b) (fun _ => And.right)).scale a
  apply o.trans
  apply exact_under
  intro n
  have j := layers_constant (J:=fun r => weighted (A r) (B r)) (P:=R) c g (rectangle v s)
    (fun r f => by rw [l _ f.1,f.2]) n
  unfold timesCost
  rw [← wt_assoc]
  exact .inl j.symm

theorem rank_cross (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (i b : N M) (s : j ≤ k) :
    let A := rankAt P X Y T i b j
    let B := rankAt P X Y T i b k
    Under (squareCost A b P) (addCost (crossCost A B b P) (timesCost b (units P))) := by
  intro A B
  have u : IndexD M A := fun r => rankD p x y t i b (Num.const _) r
  have m : IndexD M B := fun r => rankD p x y t i b (Num.const _) r
  have f : IndexD M (fun r => square (A r)) := fun r => weightedD (u r) (u r)
  have c : IndexD M (fun r => weighted (A r) (B r)) := fun r => weightedD (u r) (m r)
  apply charge_partition (layers_ad ad f (square b))
    (combine_ad (layers_ad ad c (square b)) (multiply_ad (units_ad ad) b)) p u
    (fun r _ => (rank_spec p x y t i b j r).2)
  intro a v
  let Q := fun r => P r ∧ A r = a
  have q : Region M Q := fun r => (p r).and ((u r).eq (Num.const _))
  have d : AtDepth P X Y j Q :=
    ⟨fun _ => And.left,fun r s g o w l => and_congr (iff_of_true g o)
      (by unfold A; rw [rank_fixed w l])⟩
  have h : AtDepth P X Y k Q :=
    ⟨d.1,fun _ _ v z e g => d.2 _ _ v z e (g.mono s)⟩
  have l := (rank_lower ad p x y t q d (i:=i) (a:=a) (b:=b) (fun _ => And.right)).scale a
  have g := later_rank ad p x y t i b k q h u v (fun _ => And.right)
  have w : Under (squareCost A b Q) (timesCost a (timesCost a (units Q))) := by
    apply exact_under
    intro n
    unfold timesCost
    rw [← wt_assoc]
    exact .inl (layers_constant f q (rectangle v v) (fun r z => by rw [z.2]; rfl) n)
  apply (w.trans l).trans
  apply Under.trans _ (g.add (exact_under (fun _ => wt_monoL _ v)))
  exact exact_under fun _ => .inl (wt_add _ _ _)

end IU222FO.Decode
