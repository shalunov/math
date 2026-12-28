import IU11121RowsAmount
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


theorem amount_approx {x y : Amount V} (xy : x < y) :
    ∃ δ : Amount V, 0 < δ ∧ x + δ ≤ y := by
  by_contra bad
  apply xy.not_ge
  apply reflect_sub y.cut x.cut (1+2)
  intro m hm
  obtain ⟨d,w⟩ := low_set (1 : N V) m
  let t : Amount V := ⟨_,weight_cut hm w⟩
  have lt : 0 < t := (amount_nonneg t).lt_of_ne fun h => weight_pos N.one_pos hm w
    (congrArg Amount.val h.symm)
  have small : gauge t m ≤ 1 := by
    rcases below_grid t.cut hm with e|e
    · exact le_trans (le_of_eq e) (N.nonneg _)
    have l := (frac_lt (A := gauge t m) (C := 1) hm hm).mp ((w _).mp e).2
    exact le_of_not_gt fun h => (times_lt h hm).not_gt l
  have gt : y ≤ x+t := le_of_not_ge fun le => bad ⟨_,lt,le⟩
  exact (idx_mono y.cut (x+t).cut hm gt).trans ((gauge_add x t hm).2.trans
    ((add_le_add_left (add_le_add_right small _) _).trans_eq (add_assoc _ _ _)))

def Codes (V : ZFCModel.{0}) (S : V.obj) (P : Amount V → Prop) :=
  ∀ z, V.mem z S ↔ ∃ x : Amount V, x.val = z ∧ P x

theorem amount_sup {P : Amount V → Prop} (codes : Codes V S P)
    (u : Amount V) (bound : ∀ x, P x → x ≤ u) :
    ∃ a : Amount V, (∀ x, P x → x ≤ a) ∧
    (∀ q, V.mem q a.val → ∃ x, P x ∧ V.mem q x.val) := by
  have test (q) : V.mem q (V.sUnion S) ↔ ∃ x, P x ∧ V.mem q x.val := by
    rw [V.laws.union_spec]
    constructor
    · rintro ⟨z,mz,h⟩
      obtain ⟨x,rfl,p⟩ := (codes z).mp mz
      exact ⟨_,p,h⟩
    rintro ⟨x,p,h⟩
    exact ⟨_,(codes _).mpr ⟨x,rfl,p⟩,h⟩
  refine ⟨⟨V.sUnion S,?_⟩,fun x p q m => (test q).mpr ⟨x,p,m⟩,fun q => (test q).mp⟩
  obtain ⟨b,pb,no⟩ := u.cut.1
  refine ⟨⟨b,pb,fun m => ?_⟩,?_,?_⟩
  · obtain ⟨x,p,mx⟩ := (test _).mp m
    exact no (bound x p _ mx)
  · intro q m
    obtain ⟨x,p,mx⟩ := (test _).mp m
    obtain ⟨pos,r,mr,lt⟩ := x.cut.2.1 _ mx
    exact ⟨pos,_,(test _).mpr ⟨_,p,mr⟩,lt⟩
  intro q r pos m lt
  obtain ⟨x,p,mx⟩ := (test _).mp m
  exact (test _).mpr ⟨_,p,x.cut.2.2 q r pos mx lt⟩

theorem add_sup {P : Amount V → Prop} {a x y : Amount V}
    (ne : ∃ z, P z) (read : ∀ q, V.mem q a.val → ∃ z, P z ∧ V.mem q z.val)
    (bound : ∀ z, P z → x+z ≤ y) : x+a ≤ y := by
  apply reflect_sub (x+a).cut y.cut (1+2)
  intro m hm
  have approx : ∃ z, P z ∧ gauge a m ≤ gauge z m := by
    rcases below_grid a.cut hm with h|h
    · obtain ⟨z,p⟩ := ne
      exact ⟨z,p,le_trans (le_of_eq h) (N.nonneg _)⟩
    obtain ⟨z,p,hz⟩ := read _ h
    exact ⟨_,p,below_max z.cut hm hz⟩
  obtain ⟨z,p,l⟩ := approx
  have le : gauge (x+z) m ≤ gauge y m := idx_mono (x+z).cut y.cut hm (bound z p)
  exact (gauge_add x a hm).2.trans
    ((add_le_add_left ((add_le_add_right l _).trans
      ((gauge_add x z hm).1.trans (add_le_add_left le _))) _).trans_eq (add_assoc _ _ _))

end
end IU11121.Spectra.FreshRows
