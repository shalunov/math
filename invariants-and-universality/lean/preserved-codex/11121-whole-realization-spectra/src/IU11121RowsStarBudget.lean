import IU11121RowsStableMask
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}

theorem at_most_num (fa : FiniteSet V a) (n : Iℕ V) :
    V.AtMost a n.val ↔ number V a ≤ n := by
  rw [number_le fa n.finite,number_val]

theorem star_check (sc : Scale V.toSets Φ N) (k : Iℕ V) :
    Check V.toSets .star N k.val g h ↔
      Mask V.toSets (V.app N k.val) h ∧ V.sub g h ∧
        number V h ≤ number V g + maskLimit k := by
  have fm := (show Iℕ V from ⟨_,(sc.2.1.2 _ k.num).1⟩).finite
  constructor
  · rintro ⟨mh,gh,_,test⟩
    obtain ⟨a,b,z,ad,pw,df,le⟩ := test rfl
    rw [← num_val V 3,add_iff] at ad
    subst a
    rw [binary_power] at pw
    subst b
    have fh := mask_fin fm mh
    have fz := fin_sub fh (show V.sub z h from fun _ l => ((df _).mp l).1)
    exact ⟨mh,gh,(count_decomposition fh gh df).le.trans
      (add_le_add_right ((at_most_num fz (maskLimit k)).mp le) _)⟩
  rintro ⟨mh,gh,le⟩
  obtain ⟨z,df⟩ := difference V.laws h g
  have fh := mask_fin fm mh
  have fz := fin_sub fh (show V.sub z h from fun _ l => ((df _).mp l).1)
  rw [count_decomposition fh gh df] at le
  refine ⟨mh,gh,by simp,fun _ => ⟨(k+smallNum V 3).val,_,z,?_,?_,df,
    (at_most_num fz (maskLimit k)).mpr (le_of_add_le_add_left le)⟩⟩
  · rw [← num_val V 3]
    exact add_iff.mpr rfl
  exact binary_power.mpr rfl

theorem star_budget (sc : Scale V.toSets Φ N) {k n : Iℕ V}
    (cr : Creature V.toSets .star Φ N k.val (n+1).val g P)
    (test : Check V.toSets .star N k.val g h) (ms : Mask V.toSets (V.app N k.val) s)
    (lim : number V s ≤ number V h + maskAllowance k) :
    ∃ i, V.mem i V.omega ∧ NatAdd V.toSets n.val i k.val ∧
      V.AtMost s (V.app (V.app Φ k.val) i) := by
  obtain ⟨i,mi,sum,bnd⟩ := cr.2.2.2.2.2.2 rfl
  obtain ⟨_,_,le⟩ := (star_check sc k).mp test
  let j : Iℕ V := ⟨i,mi⟩
  let r := V.app Φ k.val
  obtain ⟨rr,_,gro,_⟩ := sc.2.2 _ k.num
  let x : Iℕ V := ⟨V.app r i,(rr.2 _ mi).1⟩
  let y : Iℕ V := ⟨V.app r (V.succ i),(rr.2 _ (V.laws.infinity.1.2 _ mi)).1⟩
  have gg : x + (maskLimit k + maskAllowance k) ≤ y :=
    growth_room (α:=k) (β:=x) (γ:=y) (gro i mi)
  have fm := (show Iℕ V from ⟨_,(sc.2.1.2 _ k.num).1⟩).finite
  have gx := (at_most_num (mask_fin fm cr.2.2.1) x).mp bnd
  refine ⟨V.succ i,V.laws.infinity.1.2 _ mi,?_,(at_most_num (mask_fin fm ms) y).mpr ?_⟩
  · change NatAdd V.toSets n.val (V.succ j.val) k.val
    rw [← next_val,add_iff]
    have eq := (add_iff (B:=j)).mp sum
    rw [eq,add_assoc,add_comm (1 : Iℕ V)]
  refine lim.trans ((add_le_add_left le _).trans ?_)
  rw [add_assoc]
  exact (add_le_add_left gx _).trans gg

end
end IU11121.Spectra.FreshRows
