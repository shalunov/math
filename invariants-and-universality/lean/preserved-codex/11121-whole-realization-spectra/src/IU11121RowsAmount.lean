import IU11121RowsSpectrum
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


structure Amount (V : ZFCModel.{0}) where
  val : V.obj
  cut : Cut V.toSets val

theorem amount_eq {x y : Amount V} (e : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

instance : Zero (Amount V) := ⟨⟨_,zero_cut V⟩⟩

instance : LinearOrder (Amount V) where
  le x y := V.sub x.val y.val
  le_refl _ := fun _ e => e
  le_trans _ _ _ h k := fun _ m => k _ (h _ m)
  le_antisymm _ _ h k := amount_eq (sub_eq h k)
  le_total x y := cut_total x.cut y.cut
  toDecidableLE := Classical.decRel _

theorem amount_nonneg (x : Amount V) : 0 ≤ x := fun _ e => (V.laws.empty_spec _ e).elim

instance : _root_.Add (Amount V) where
  add x y := ⟨_,(add_exists x.cut y.cut).choose_spec.1⟩

theorem amount_sum (x y : Amount V) : Add V.toSets x.val y.val (x+y).val :=
  (add_exists x.cut y.cut).choose_spec.2

theorem amount_read (x y z : Amount V) : Add V.toSets x.val y.val z.val ↔ x+y = z := by
  refine ⟨fun e => amount_eq (sub_eq ?_ ?_),fun e => e ▸ amount_sum x y⟩
  · exact add_mono x.cut y.cut (x+y).cut x.cut y.cut z.cut (amount_sum x y) e
      (fun _ h => h) (fun _ h => h)
  exact add_mono x.cut y.cut z.cut x.cut y.cut (x+y).cut e (amount_sum x y)
    (fun _ h => h) (fun _ h => h)

def gauge (a : Amount V) (m : N V) := idx V a.val m

theorem gauge_add (x y : Amount V) (hm : 0 < M) :
    gauge x M + gauge y M ≤ gauge (x+y) M + 1 ∧
    gauge (x+y) M ≤ gauge x M + gauge y M + 2 :=
  sum_grid x.cut y.cut (x+y).cut (amount_sum x y) hm

theorem amount_comm (x y : Amount V) : x+y = y+x := by
  have le (a b : Amount V) : a+b ≤ b+a := by
    apply reflect_sub (a+b).cut (b+a).cut (1+2)
    intro m hm
    have h := (gauge_add a b hm).2
    rw [add_comm (gauge a m)] at h
    exact h.trans ((add_le_add_left (gauge_add b a hm).1 2).trans_eq (add_assoc _ _ _))
  exact le_antisymm (le x y) (le y x)

theorem amount_assoc (x y z : Amount V) : x+y+z = x+(y+z) := by
  have le (a b c : Amount V) : a+b+c ≤ a+(b+c) := by
    apply reflect_sub (a+b+c).cut (a+(b+c)).cut (1+1+2+2)
    intro m hm
    change gauge (a+b+c) m ≤ _
    calc
      _ ≤ gauge (a+b) m + gauge c m + 2 := (gauge_add _ _ hm).2
      _ ≤ gauge a m + gauge b m + 2 + gauge c m + 2 :=
        add_le_add_left (add_le_add_left (gauge_add a b hm).2 _) _
      _ = gauge a m + (gauge b m + gauge c m) + 2 + 2 := by ac_rfl
      _ ≤ gauge a m + (gauge (b+c) m + 1) + 2 + 2 :=
        add_le_add_left (add_le_add_left (add_le_add_right (gauge_add b c hm).1 _) _) _
      _ = gauge a m + gauge (b+c) m + 1 + 2 + 2 := by rw [add_assoc (gauge a m) (gauge (b+c) m)]
      _ ≤ gauge (a+(b+c)) m + 1 + 1 + 2 + 2 :=
        add_le_add_left (add_le_add_left (add_le_add_left (gauge_add a (b+c) hm).1 _) _) _
      _ = gauge (a+(b+c)) m + (1+1+2+2) := by ac_rfl
  apply le_antisymm (le x y z)
  rw [amount_comm x (y+z),amount_comm y z,amount_comm (x+y) z,amount_comm x y]
  exact le z y x

instance : AddCancelCommMonoid (Amount V) where
  add_assoc := amount_assoc
  add_comm := amount_comm
  zero_add x := (amount_read 0 x x).mp (.inl ⟨rfl,rfl⟩)
  add_zero x := (amount_read x 0 x).mp (.inr (.inl ⟨rfl,rfl⟩))
  add_left_cancel a := by
    intro b c e
    exact amount_eq (cancel_add a.cut b.cut c.cut (a+b).cut (amount_sum a b)
      ((amount_read a c (a+b)).mpr e.symm))
  nsmul := nsmulRec

instance : IsOrderedCancelAddMonoid (Amount V) where
  add_le_add_left a b ab c := add_mono a.cut c.cut (a+c).cut b.cut c.cut (b+c).cut
    (amount_sum a c) (amount_sum b c) ab (fun _ h => h)
  le_of_add_le_add_left a b c h := by
    by_contra bad
    have bc := le_of_not_ge bad
    have k : a+c ≤ a+b := add_mono a.cut c.cut (a+c).cut a.cut b.cut (a+b).cut
      (amount_sum a c) (amount_sum a b) (fun _ m => m) bc
    exact bad (le_of_eq (add_left_cancel (le_antisymm h k)))

end
end IU11121.Spectra.FreshRows
