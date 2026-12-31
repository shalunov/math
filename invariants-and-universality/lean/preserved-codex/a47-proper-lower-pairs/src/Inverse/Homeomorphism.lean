import Inverse.Invert
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

theorem delay_local (h : Agree Z W n) (i : N M) : Agree (delay Z i) (delay W i) n := by
  intro k p
  rw [delay_bit,delay_bit,lag,lag]
  rcases total i k with a|a
  · obtain ⟨m,rfl⟩ := apart a
    rw [cut_plus,h _ (llt (leQ _ _) p)]
  rw [ite_eq_left a,ite_eq_left a]

theorem toggle_both (a : Agree X Y n) (b : Agree Z W n) :
    Agree (toggle X Z) (toggle Y W) n := by
  intro i l
  rw [toggle_bit,toggle_bit,a _ l,b _ l]

theorem forward_modulus (a : Agree P Q n) (b : Agree Z W n) (i : N M) :
    Agree (share P Z i) (share Q W i) n := toggle_both a (delay_local b i)

theorem reverse_modulus (g : i < j)
    (a : Agree (share P Z i) (share Q W i) (plus i n))
    (b : Agree (share P Z j) (share Q W j) (plus i n)) :
    Agree P Q n ∧ Agree Z W n := by
  have t : Agree Z W n := by
    apply D.ind (r:=fun m => m ≤ n → Agree Z W m) _ _ _ n (refl _)
    · let m := Num.norm (V.root M)
      exact (m.le (Num.const n)).imp (agreeD (RV.const Z) (RV.const W) m)
    · exact fun _ k p => (nlt (zle _) p).elim
    intro m u l k p
    have v := u (ll (.inr (next _)) l)
    rcases ltS.mp p with rfl|y
    · have h := strictR i (Sle.mp l)
      rw [←extract_bit P Z i j _,←extract_bit Q W i j _,a _ h,b _ h]
      unfold lag
      split
      · rfl
      rename_i d
      rw [v _ (earlier g ((total _ _).resolve_right d))]
    exact v _ y
  have w := toggle_both (a.mono (leQ _ _)) (delay_local t i)
  simp only [share,toggle_cancel] at w
  exact ⟨w,t⟩

theorem masks_inj (g : i < j)
    (a : share P Z i = share Q W i) (b : share P Z j = share Q W j) : P = Q ∧ Z = W := by
  have h (n) : Agree P Q n ∧ Agree Z W n :=
    reverse_modulus g (by rw [a]; exact fun _ _ => rfl) (by rw [b]; exact fun _ _ => rfl)
  exact ⟨Real.by_bit (fun i => (h (S i)).1 _ (next _)),
    Real.by_bit (fun i => (h (S i)).2 _ (next _))⟩

/-- Every product neighbourhood contains a preimage of each pair
matching the old outputs on a specified finite prefix. -/
theorem masks_open (g : i < j)
    (a : Agree (share P Z i) X (plus i n))
    (b : Agree (share P Z j) Y (plus i n)) :
    ∃ Q W, Agree P Q n ∧ Agree Z W n ∧ share Q W i = X ∧ share Q W j = Y := by
  have u : Agree X Y i := by
    intro k l
    have e := tll l (leP i n)
    exact (a _ e).symm.trans ((share_initial g P Z _ l).trans (b _ e))
  obtain ⟨Q,W,x,y⟩ := (range_exact g).mpr u
  have d := reverse_modulus (P:=P) (Z:=Z) (Q:=Q) (W:=W) (n:=n) g (by rwa [x]) (by rwa [y])
  exact ⟨Q,W,d.1,d.2,x,y⟩

end Inverse
