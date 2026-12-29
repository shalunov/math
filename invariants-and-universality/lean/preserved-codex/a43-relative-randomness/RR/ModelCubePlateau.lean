import RR.ModelCubeNoAtom
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

open OpenMass
variable {Z B : Real M}

def Covered (Z : Real M) (w j : N M) := ∀ i, i < lo w →
  ∃ p, BoundAt Z (look w i) 1 1 p ∧ weight (look w i) (S (S p)) ≤ j

def Affordable (Z B : Real M) (e t j : N M) :=
  ∃ w, Covered Z w j ∧ BoundAt B (coordinate (slot e w)) 0 (S 1) (S t)

def Common (Z B : Real M) (l t j : N M) :=
  ∀ e, e < l → Affordable Z B e t j

theorem covered_mono (v : Covered Z w i₀) (s : i₀ ≤ n) : Covered Z w n := by
  intro i u
  obtain ⟨p,a,b⟩ := v i u
  exact ⟨p,a,ll b s⟩

theorem covered_eventually (z : Coordinates Z) (v : Shows w Z) :
    ∃ j, Covered Z w j := by
  let P := fun i p => BoundAt Z (look w i) 1 1 p
  have d : SeqDef M P := by
    intro Γ A i p u y
    have a := (FnV.fixed (comparePC (M:=M) ((kon w).look ident.left)
      (kon 1) (kon 1) ident.right).1).call (u.cp y)
    simpa only [P,BoundAt,lo_cp,hi_cp] using (bitD (RV.const Z) a).eq (Num.const 1)
  obtain ⟨r,h⟩ := finite_witness d (lo w) (fun _ l => z.margin _ (v _ l))
  let f := fun i => weight (look w i) (S (S (look r i)))
  have b : Inside f := by
    let i := Num.norm (V.root M)
    have u := (Num.const w).look i
    exact graph_exists (u.lo.s.add (u.hi.hi.hi.lo.add ((Num.const r).look i).s.s))
  obtain ⟨j,t⟩ := finite_bound b (lo w)
  exact ⟨j,fun i u => ⟨_,h i u,t i u⟩⟩

theorem flag_plateau (v : Brackets f) (s : Covered (record f) w n)
    (c : Rounding.Close f a n) : flag w a = 1 := by
  have h := bump_support (plateau v c (pow_pos 0))
  apply ite_eq_left
  intro i l
  obtain ⟨_,q,r⟩ := s i l
  exact transfer (coordinates v) (coordinates (rational_brackets _)) q h r

theorem covered_test (u : Computes (Null M) f) (v : Computes (Null M) g) :
    Test (fun i x => Covered x (f i) (g i)) := by
  apply Test.every (F:=fun i j x => ∃ p, BoundAt x (look (f i) j) 1 1 p ∧
    weight (look (f i) j) (S (S p)) ≤ g i) _ u.left
  apply Test.ex (F:=fun i p x => BoundAt x (look (f (lo i)) (hi i)) 1 1 p ∧
    weight (look (f (lo i)) (hi i)) (S (S p)) ≤ g (lo i))
  have t := (u.ap ident.left.left).look ident.left.right
  exact (test_bit (comparePC t (kon _) (kon _) ident.right)).both
    (test_check (Check.le (t.left.succ.add (t.right.right.right.left.add ident.right.succ.succ))
      (v.ap ident.left.left)))

theorem affordable_test {r : Fn M} (d : Op M)
    (u : Computes (Null M) f) (v : Computes (Null M) g) (q : Computes (Null M) r) :
    Test (fun i x => Affordable x (Listing.run d x) (f i) (g i) (r i)) := by
  apply Test.ex (F:=fun i w x => Covered x w (r i) ∧
    BoundAt (Listing.run d x) (coordinate (slot (f i) w)) 0 (S 1) (S (g i)))
  apply (covered_test ident.right (q.ap ident.left)).both
  exact Test.pull d (A:=fun _ x => x) (test_bit ident.right)
    (comparePC (coordinatePC (slotPC (u.ap ident.left) ident.right))
      (kon _) (kon _) (v.ap ident.left).succ)

theorem common_test (d : Op M) (v : Computes (Null M) f) :
    Test (fun i x => Common x (Listing.run d x) (f (lo i)) (S (precision (lo i))) (hi i)) :=
  Test.every (F:=fun i e x => Affordable x (Listing.run d x) e (S (precision (lo i))) (hi i))
    (affordable_test d ident.right ((precision_inside M).ap ident.left.left).succ ident.left.right)
    (v.ap ident.left)

end RR.Internal.Cubical
