import ChartBound874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open IU862.Native.Arithmetic IU862.Native.Iteration IU882
variable {k i j m : N B}

variable {I X Y U T R C Z F W H L e x y g : B.obj}
variable (z : ZF B.toSets)

variable {E D P K O a μ : B.obj}
open IU.SmallTests.DMeasure
include z

open IU892Transfer (native)
local notation "RZ" => native (sm_zf z) (sm_omega z)
variable {S Y' : B.obj}

theorem ordinal_kf {x : B.obj} (t : B.mem x B.omega) : KF B.toSets x := by
  obtain ⟨f,p⟩ := table z x x (V.root B) (fun _ => id)
  exact z.kfinite ⟨x,t,_,f,fun a b m n e => (p _ m).symm.trans (e.trans (p _ n)),
    fun a m => ⟨a,m,p a m⟩⟩

theorem finite_closed_alternative (ad : IU874.AD B.toSets)
    (hi : finite B.toSets I) (ne : ∃ i, B.mem i I)
    (hc : maps B.toSets B.omega B.two C) (hz : maps B.toSets I C Z)
    (h : IU892Transfer.Fair (sm_zf z) (sm_omega z) μ C)
    (q : ∀ w, B.mem w F ↔ B.mem w Z ∧ ¬ B.mem w E) :
    ∃ U T, OpenEvent B.toSets C I U ∧ KF B.toSets T ∧ (∃ t, B.mem t T) ∧
      (∀ n, B.mem n B.omega → ∀ D X H S,
        IU874.Level B.toSets C I U n D X → (∀ x, B.mem x H ↔ B.mem x X ∧ ¬ B.mem x D) →
        product B.toSets H T S → B.AtMost X S) ∧
      ((∀ x, B.mem x Z → ¬ B.mem x U → B.mem x E) ∨
       (∀ x, B.mem x Z → ¬ B.mem x U → B.mem x F)) := by
  obtain ⟨k,e,r⟩ := enumeration z hi ne
  have fine := fine_coin (sm_zf z) (sm_omega z) (sm_cantor z hc) h
  obtain ⟨K,U,d,ck,m,_,p,s,u,w⟩ := closed_section z ad r hc hz h.1 fine q
  let b : N RZ := ⟨d,m⟩
  have a := to_dyadic (sm_zf z) (sm_omega z) h.1 b B.one
    ⟨B.empty,B.empty_spec,(z.succ_mem · _)⟩ p
  exact ⟨U,(IU821FO.pow b).v,s,ordinal_kf z (IU821FO.pow b).ok,⟨_,IU821FO.pow_pos b⟩,
    fun n hn _ _ _ _ l c f => survive_bound z r hc h ck b a u ⟨n,hn⟩ l c f,w⟩

#print axioms ordinal_kf
#print axioms finite_closed_alternative
end IU874.Link
