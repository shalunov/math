import IU13BRunCapture

namespace IU13B1.RealRun
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b c f i j k χ x y z : V.obj}
variable {E F R L P N D Q p q r d s t u v w n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000


open IU13B2.Dyadic.FirstTrace

theorem bad_row [Countable V.obj] (sys : System V P L T D φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {A D' B W P' : (extension M g).obj}
    (top : ∀ U, (extension M g).mem U W ↔ CantorOpen (extension M g) U)
    (s : Generated (extension M g) (C (extension M g)) W B)
    (prod : (extension M g).Product (C (extension M g)) (C (extension M g)) P')
    (sec : Sections (extension M g) (C (extension M g)) B A)
    (neg : complement (extension M g) P' A D')
    (trace : JointTrace (extension M g) B A D')
    (bad : let E := extension M g
      ∀ Z S h k, output E E.omegaTwo E.omegaOne E.omega Z →
        (∀ u, real E u → ∃ α, E.mem α E.omegaTwo ∧ Occurs E Z α u) →
        Stationary E S → Pairing E h → Numbering E k → BadRow E Z S h k A D') :
    Defect sys M g A D' B := by
  obtain ⟨Y,R,r,t,Z,U,m,l,b,all⟩ := stage_list sys hc M g
  obtain ⟨h,p⟩ := pairing_exists V
  obtain ⟨k,n⟩ := numbering V
  let v := checkInclusion M g
  have p' := pairing_image v p
  have n' := numbering_image v n
  obtain ⟨F,c⟩ := SyntaxTree.columns top s p' sec
  obtain ⟨S,d,o⟩ := columns sys hc M g (A := A) c.1
  obtain ⟨β,z,a₁⟩ := bad _ _ _ _ b all d p' n'
  obtain ⟨a,i,cf,rfl,Q,c₀,f,j,w,_,q,ch,_,_,B₀,f₀,rel,_,e⟩ := o β z
  let N := Cross.graph (cut_order sys.iter.orderOn c₀)
  let u := checkInclusion N f
  have rows := all_rows sys M g r t i cf c₀ N f j w m l (full_omega_two sys hc M g)
  obtain ⟨R₁,t₁⟩ := cut_exists V P (V.succ a)
  obtain ⟨stage,X₁,Y₁,U₁,H₁,mounted⟩ := mount sys i c₀ t₁
  obtain ⟨A₀⟩ := stock_exists (stage.world g)
  obtain ⟨z₀,tow⟩ := active_tower stage mounted M g j q A₀
  refine ⟨Z,S,b,all,d,a,i,cf,z,_,_,stage,X₁,Y₁,U₁,H₁,mounted,j,w,A₀,z₀,?_⟩
  refine failure z₀ (extension_countable N f) ch tow rows (h := F) (f₀ := f₀) ?_ rel e prod neg trace
    (pairing_image u p) (numbering_image u n) ?_
  · rw [w]
    exact c
  rw [w,w]
  exact a₁

end IU13B1.RealRun
