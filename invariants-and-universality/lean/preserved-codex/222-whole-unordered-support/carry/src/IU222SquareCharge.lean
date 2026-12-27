import IU222RankCross
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {A₁ B : Real M → N M} {P : Real M → Prop} {a b c : N M}

def gap (a c : N M) := if a ≤ c then IU823FO.cut c a else IU823FO.cut a c

theorem gapD {a c : Γ → N M} (p : Num A a) (q : Num A c) :
    Num A (fun t => gap (a t) (c t)) :=
  Num.cond (p.le q) (q.cut p) (p.cut q)

theorem gap_le (u : a ≤ b) (v : c ≤ b) : gap a c ≤ b := by
  rcases total a c with h|h
  · rw [gap,ite_eq_left h]
    obtain ⟨i,rfl⟩ := IU821FO.apart h
    rw [cut_plus]; exact ll (leQ _ _) v
  rw [gap,ite_eq_right (fun e => nlt e h)]
  obtain ⟨i,rfl⟩ := IU821FO.apart (.inr h)
  rw [cut_plus]; exact ll (leQ _ _) u

theorem expand_square (a i : N M) :
    plus (square i) (plus (weighted a (plus a i)) (weighted a (plus a i))) =
      plus (square a) (square (plus a i)) := by
  unfold square
  rw [IU823FO.comm (weighted i i),wt_add (plus a i),wt_comm (plus a i) a,
      wt_comm (plus a i) i,wt_add i,wt_comm i a,wt_add a]
  simp only [add_assoc]
  rw [← add_assoc (weighted a i) (weighted a a),IU823FO.comm (weighted a i) (weighted a a),add_assoc]

theorem gap_square (a c : N M) :
    plus (square (gap a c)) (plus (weighted a c) (weighted a c)) =
      plus (square a) (square c) := by
  rcases total a c with h|h
  · rw [gap,ite_eq_left h]
    obtain ⟨i,rfl⟩ := IU821FO.apart h
    rw [cut_plus]; exact expand_square _ _
  rw [gap,ite_eq_right (fun e => nlt e h),wt_comm a c,IU823FO.comm (square a)]
  obtain ⟨i,rfl⟩ := IU821FO.apart (.inr h)
  rw [cut_plus]; exact expand_square _ _

def diffCost (A B : Real M → N M) (b : N M) :=
  squareCost (fun r => gap (A r) (B r)) b

theorem square_ad (ad : AD M) (a : IndexD M A₁) (b : N M) :
    Additive M (squareCost A₁ b) :=
  layers_ad ad (fun r => weightedD (a r) (a r)) _

theorem cross_ad (ad : AD M) (a : IndexD M A₁) (c : IndexD M B) (b : N M) :
    Additive M (crossCost A₁ B b) :=
  layers_ad ad (fun r => weightedD (a r) (c r)) _

theorem square_const (a : IndexD M A₁) (p : Region M P)
    {v : N M} (l : v ≤ b) (h : ∀ r, P r → A₁ r = v) (k : N M) :
    squareCost A₁ b P k = weighted (square v) (units P k) :=
  layers_constant (fun r => weightedD (a r) (a r)) p (rectangle l l)
    (fun r u => by rw [h r u]; rfl) k

theorem quadratic_under (ad : AD M) (p : Region M P) (u : IndexD M A₁) (v : IndexD M B)
    (l : ∀ r, P r → A₁ r ≤ b) (m : ∀ r, P r → B r ≤ b) :
    Under (addCost (diffCost A₁ B b P) (addCost (crossCost A₁ B b P) (crossCost A₁ B b P)))
      (addCost (squareCost A₁ b P) (squareCost B b P)) := by
  have g : IndexD M (fun r => gap (A₁ r) (B r)) := fun r => gapD (u r) (v r)
  have f := combine_ad (square_ad (A₁:=fun r => gap (A₁ r) (B r)) ad g b) (combine_ad (cross_ad ad u v b) (cross_ad ad u v b))
  have h := combine_ad (square_ad ad u b) (square_ad ad v b)
  apply charge_partition f h p u l
  intro i a
  let Q := fun r => P r ∧ A₁ r = i
  have q : Region M Q := fun r => (p r).and ((u r).eq (Num.const _))
  apply charge_partition f h q v (fun r z => m r z.1)
  intro j c
  let R := fun r => Q r ∧ B r = j
  have t : Region M R := fun r => (q r).and ((v r).eq (Num.const _))
  have w : IndexD M (fun r => weighted (A₁ r) (B r)) := fun r => weightedD (u r) (v r)
  apply exact_under
  intro k
  have z := layers_constant (J:=fun r => weighted (A₁ r) (B r)) w t
    (rectangle a c) (fun r e => by rw [e.1.2,e.2]) k
  have d := square_const (A₁:=fun r => gap (A₁ r) (B r)) g t (gap_le a c) (fun r e => by rw [e.1.2,e.2]) k
  unfold combine addCost crossCost
  rw [d,z,square_const u t a (fun _ e => e.1.2),square_const v t c (fun _ e => e.2)]
  simp only [wt_comm _ (units R k),← wt_add]
  rw [wt_add i,gap_square]
  exact refl _

end IU222FO.Decode
