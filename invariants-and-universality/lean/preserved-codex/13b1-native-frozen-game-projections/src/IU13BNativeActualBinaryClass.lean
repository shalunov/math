import IU13BNativeBinaryActual
import IU13BNativeBinaryPayoffClass
import LoomOriginal

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree.Construction
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Skipped
open IU11121.Forcing IU11121.Extension

namespace IU13B1.Sparse

variable {V : ZFCModel.{0}} {P L T D : V.obj} {φ ψ : Formula} {G : Set V.obj}

theorem actual_binary_obstruction_classes (sys : System V P L T D φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (gen : Generic (internalOrder sys.iter.orderOn) G) {δ κ : (extension M gen).obj}
    (b : NativeBinaryObstruction sys M gen δ κ) :
    let E := extension M gen
    ∃ R S, Two E (E.atPair R) ∧ Two E (fun l r => ¬E.atPair R l r) ∧
      Two E (E.atPair S) ∧ Two E (fun l r => ¬E.atPair S l r) ∧
      (¬won E R ∨ ¬won E S) := by
  obtain ⟨_,_,_,F,d,_,_,_,_,card,_,dm,di,_,_,_,A,B,Q,H,_,_,_,_,_,_,pay,opp,_,_,_,_,
    ⟨k,num,game⟩,d₀,a,b,P₀,T₀,pad,pack,f,g,h,R,S,codec,red,blue,fail⟩ := b
  let E := extension M gen
  obtain ⟨_,chart⟩ := E.cartesian E.omega E.omega
  obtain ⟨π,πm,πi⟩ := E.omega_square chart
  have grid : Grid E π := ⟨_,chart,πm,πi⟩
  obtain ⟨_,_,r,s,rr,sr,q,h,_⟩ := game
  obtain ⟨r₁,r₂⟩ := native_binary_payoff_both_classes grid num dm
    (fun a b _c ha hb ea eb => di _ _ ha hb ((map_at dm ea).trans (map_at dm eb).symm))
    rr sr q codec red card pay
  obtain ⟨s₁,s₂⟩ := native_binary_payoff_both_classes grid num dm
    (fun a b _c ha hb ea eb => di _ _ ha hb ((map_at dm ea).trans (map_at dm eb).symm))
    sr rr h codec blue card opp
  exact ⟨R,S,r₁,r₂,s₁,s₂,fail⟩

end IU13B1.Sparse
