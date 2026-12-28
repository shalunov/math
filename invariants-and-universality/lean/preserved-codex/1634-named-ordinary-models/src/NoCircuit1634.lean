import CircuitTruth1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {V σ a b F : ZFSet.{u}} {P Q R : InternalForcing M}
    (J : IsProduct P Q R) (w : IsCohen M V omega Q) {G : Set R.Conditions}

def SatisfiesCircuit (M b a V F H : ZFSet.{u}) :=
  ∃ X ∈ M, ∃ Y ∈ M, ∃ W ∈ M, ∃ L ∈ M, ∃ T ∈ M, CircuitOrder W ∧
    CircuitLaw M b a omega ∅ V F H one X Y W L T

include B J w in
theorem no_circuit (d : ClosedIn P) (v : Ranked M V) (r : Ranked M Q.carrier)
    (g : Generic R G) (s : StepBound M a b) (h : StepBound M omega a) (n : NoCollapse R G b)
    (fm : F ∈ M) (f : Injects (prod b a) V F) (b' : ProjectRead Q R V J.right σ) :
    ¬ SatisfiesCircuit (extension R G) b a V F (val R G σ) := by
  rintro ⟨_,x,_,y,_,w',_,l,_,t,o,e⟩
  obtain ⟨X,xm,xn,rfl⟩ := (mem_extension R _ _).mp x
  obtain ⟨Y,ym,yn,rfl⟩ := (mem_extension R _ _).mp y
  obtain ⟨W,wm,wn,rfl⟩ := (mem_extension R _ _).mp w'
  obtain ⟨L,lm,ln,rfl⟩ := (mem_extension R _ _).mp l
  obtain ⟨T,tm,tn,rfl⟩ := (mem_extension R _ _).mp t
  obtain ⟨p,u,pers⟩ := circuit_persists B g s.mem h.mem v.1 fm b'.1 b'.2.1
    xm xn ym yn wm wn lm ln tm tn e
  obtain ⟨A,m,_,k⟩ := keep_condition B J w p u
  obtain ⟨C,c,q⟩ := free_code B J w d v r g wm wn
  obtain ⟨D,z,j⟩ := free_code B J w d v r g lm ln
  obtain ⟨E,a',y'⟩ := free_code B J w d v r g tm tn
  have b₀ := B.omega_square
  have small := (m.sum B c b₀).sum B (z.sum B a' b₀) b₀
  obtain ⟨i,ib,k',ka,ξ,mξ,sξ,iξ,jξ⟩ := flip_inputs B J w d v r g ym yn xm xn s h n fm f small
  have aξ := (pair_mem_prod.mp (f.1.1 mξ)).2
  simp only [mem_union,not_or] at sξ
  have g' := changed_generic B J w v.1 (B.transitive v.1 aξ) g
  obtain ⟨S,_,c₀,l₀⟩ := e _ ib _ ka
  obtain ⟨S',_,c₁,l₁⟩ := pers g' (k _ sξ.1.1) _ ib _ ka
  have eq := gates_unique o l₀ l₁ (q _ aξ sξ.1.2) (j _ aξ sξ.2.1) (y' _ aξ sξ.2.2)
    (not_not.mp jξ) (not_not.mp iξ)
  have aux (H : ZFSet.{u}) :
      (∃ t ∈ V, pair (pair i k') t ∈ F ∧ pair t one ∈ H) ↔ pair ξ one ∈ H := by
    refine ⟨?_,fun u => ⟨_,aξ,mξ,u⟩⟩
    rintro ⟨_,_,u,b⟩
    exact func_single f.1 u mξ ▸ b
  have fixed := ((c₁.trans (aux _)).symm.trans eq).trans (c₀.trans (aux _))
  exact iff_not_self (fixed.symm.trans (signal_flip B J w v.1 g b' aξ))

end IU1634.Internal
