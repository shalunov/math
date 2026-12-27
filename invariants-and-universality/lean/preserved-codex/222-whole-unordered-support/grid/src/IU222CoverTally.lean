import IU222DirectionCap
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Stopping
set_option maxHeartbeats 6500000
variable {P Q U : Real M → Prop} {X Y : Real M → Real M} {J F H : Real M → N M}
    {T : N M → Real M → Prop} {B R : N M → Real M → N M}
    {a b c d i j k m n o l q z : N M} {r s : Real M}


open Directions
variable {G : M.obj} {x C E u v : Real M} {f g : Fn M}
    {J₀ L T₀ U₀ V₀ : N M → Real M → N M} {W : Stream M} {h : N M}

open IU863.Labels.Walsh

theorem tally_cast (h : Indices M B) (n : N M) (r : Real M) :
    num (tally B n r) = sum n (fun i => num (B i r)) := by
  have w : ZI (fun i => num (B i r)) := fun _ _ _ i => ZV.nat (h i (RV.const r))
  refine D.ind (r:=fun n => num (tally B n r) = sum n (fun i => num (B i r))) ?_ ?_ ?_ n
  · let i := Num.norm (V.root M)
    exact (ZV.nat (tallyD h i (RV.const _))).eq (w.atSum i)
  · rw [tally_zero h,n0,sum0 w]
  intro n e; rw [tally_s h,nadd,e,sums w]

theorem sum_one {J : N M → Z M} (q : ZI J) (v : ∀ i, 0 ≤ J i) (p : a < n) :
    J a ≤ sum n J := by
  have d : ZI (fun i => oneAt (i = a) (J a)) :=
    fun _ _ _ i => oneD (i.eq (Num.const _)) (ZV.const _)
  have h := sumLe (n:=n) d q (by
    intro i _
    by_cases z : i = a
    · subst i; rw [one_yes rfl]; grind
    rw [one_no z]; exact v i)
  rwa [sumPoint,one_yes p] at h

theorem cover_tally {A₀ : N M → N M → N M} (h : Indices M B)
    (u : ZII (fun i j => num (A₀ i j)))
    (a : ∀ i, i < n → sum m (fun j => num (A₀ i j)) ≤ num c)
    (p : ∀ j, j < m → B j r ≠ 0 → ∃ i, i < n ∧ A₀ i j = B j r) :
    tally B m r ≤ weighted n c := by
  have z : ZII (fun j i => num (A₀ i j)) := fun _ _ _ _ j i => u i j
  have w : ZI (fun j => num (B j r)) := fun _ _ _ i => ZV.nat (h i (RV.const _))
  have e := sumLe (n:=m) w (z.across n) (by
    intro j l
    by_cases b : B j r = 0
    · rw [b,n0]
      have e := sumLe (n:=n) (ziC 0) (z.row j) (fun _ _ => nn _)
      rw [sumC] at e; grind
    obtain ⟨i,y,g⟩ := p j l b
    rw [← g]; exact sum_one (z.row j) (fun _ => nn _) y)
  rw [exchange z] at e
  have g := sumLe (u.across m) (ziC (num c)) a
  rw [sumC] at g
  apply nle.mp
  rw [tally_cast h,Switch.nweight]
  grind

theorem other_word (p : Chart d g) (w : Level d a) (q : digitWord o d j r ≠ a) :
    ∃ i, i < pow d ∧ Nonzero d (unword (g i)) ∧ displaced o d j r (unword (g i)) = a := by
  obtain ⟨s,rfl⟩ := w
  let x := letters o d j r
  let y := addBits s x
  obtain ⟨i,e,v⟩ := (p.2.2 (Cyl y d)).mp ⟨_,rfl⟩
  have t : Agree y (unword (g i)) d := by rw [v]; exact agreeCyl (unword_cyl _)
  refine ⟨i,e,?_,?_⟩
  · apply Directions.nonzero_move t
    apply byContradiction
    intro a
    apply q
    apply cyl_eq
    intro k l
    by_cases h : bit s k = bit x k
    · exact h.symm
    exact (a ⟨k,l,by rw [show y = addBits s x from rfl,add_bit,ite_eq_right h]⟩).elim
  have u : Agree (addBits y x) (addBits (unword (g i)) x) d := add_move t (fun _ _ => rfl)
  unfold y at u
  rw [cancel_add] at u
  exact (cyl_eq u).symm

end Stopping
end IU222FO.Decode
