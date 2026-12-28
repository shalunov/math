import SecondSquare1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}

/-- Both power sets are compared with the *same checked* ordinal.
Countable closure of the continuum follows by internal graph codes. -/
def ScaleAt (V : ZFCModel.{0}) (T : V.obj) :=
  V.Next V.omegaTwo T ∧ V.Equinum (V.power V.omega) V.omegaTwo ∧ V.CountablePower V.omegaTwo ∧
    V.Equinum (V.power V.omegaOne) T ∧ V.Equinum (V.power V.omegaTwo) T

theorem third_powers (a : Base V T) (e : Coded V P) (cc : Chain P V.omega)
    (s : OrderSize P V.omegaTwo) (g : Generic P G) (h : o ∈ G)
    (z : (carrier e g o).ZFC)
    (l : (carrier e g o).AtMost (inc g o V.omegaTwo) ((carrier e g o).power (inc g o V.omega))) :
    ScaleAt (model e g o z) (inc g o T) := by
  let E := model e g o z
  obtain ⟨n,_,_,i,j⟩ := a.2.1
  have high := higher (inf_two V) n
  have r := sub_bound (n.1.1.1 _ n.2.1)
  have m : Chain P V.omegaTwo :=
    fun A k => IU16410.ZFCModel.trans (cc _ k) (sub_bound (inf_sub (inf_two V)))
  obtain ⟨C,c,d⟩ := id s
  have b := chain_power e m (inf_two V) high r (V.refl_bound _) j
    ⟨C,c,IU16410.ZFCModel.trans d r⟩ g h z
  have big : E.Equinum (E.power E.omegaTwo) (inc g o T) :=
    antisymm (M:=E) b (power_lift e g h z (sym_bound j))
  have mid : E.Equinum (E.power E.omegaOne) (inc g o T) :=
    antisymm (M:=E) (IU16410.ZFCModel.trans (M:=E)
      (power_mono (M:=E) (sub_bound (E.laws.omegaTwo_spec.1.1.1 _ E.laws.omegaTwo_spec.2.1))) b)
      (power_lift e g h z (sym_bound i))
  have re : E.Equinum (E.power E.omega) E.omegaTwo := antisymm (M:=E) (Tail.upper a e cc s g h z) l
  exact ⟨inc_next e g h n (ccc_preserves e g h cc _ high),re,count_real (V:=E) re,mid,big⟩

end IU1636.Relative
