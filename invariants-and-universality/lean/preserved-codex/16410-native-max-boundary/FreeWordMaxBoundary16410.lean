import FreeWordReducedJoin16410

/-! Products of two reduced words: the initial pop segment stops
at the least internal push, or at the end. The surviving original
left prefix and right suffix concatenate to the actual reduced product. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000
set_option maxRecDepth 7100

namespace IU16410.FreeWord
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

theorem maximal_boundary_product {S opp D n k l r : M.obj} {G : GroupCode M}
    (char : ∀ z, M.mem z G.carrier ↔ Code M S M.omega opp z)
    (T : ProductTable M S G.carrier opp D G.mul)
    (hn : M.mem n M.omega) (hk : M.mem k M.omega)
    (L : M.Map l n S) (R : M.Map r k S) (redL : Reduced M opp l) (redR : Reduced M opp r) :
    ∃ trace i m leftPart j f first suffix g out,
      FiniteRun M G.carrier opp r k (M.ordered n l) trace ∧ M.mem i (M.succ k) ∧
      (∀ t, M.mem t i → ¬PushAt M opp r trace t) ∧
      (i = k ∨ (M.mem i k ∧ PushAt M opp r trace i)) ∧
      M.mem m M.omega ∧ M.Map leftPart m S ∧ Prefix M leftPart l ∧ Reduced M opp leftPart ∧
      M.app trace i = M.ordered m leftPart ∧
      M.mem j M.omega ∧ NatOffset M i f ∧ M.app f j = k ∧ M.Map first i S ∧ M.Map suffix j S ∧
      JoinedMap M S i j f first suffix r ∧ Reduced M opp suffix ∧
      NatOffset M m g ∧ JoinedMap M S m j g leftPart suffix out ∧ Reduced M opp out ∧
      G.prod (M.ordered n l) (M.ordered k r) = M.ordered (M.app g j) out := by
  have leftCode : Code M S M.omega opp (M.ordered n l) := code_read.mpr ⟨hn,L,redL⟩
  have rightCode : Code M S M.omega opp (M.ordered k r) := code_read.mpr ⟨hk,R,redR⟩
  obtain ⟨u,U,_⟩ := finite_run_from_stack char leftCode R hk
  obtain ⟨i,iK,no,firstPush⟩ := first_push (opp := opp) (word := r) (trace := u) hk
  obtain ⟨m,w,mω,W,redW,pre,eqLeft⟩ := popped_left_prefix char R hk U iK no i
    ((M.mem_succ _ _).mpr (.inr rfl))
  have iω := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hk) _ iK
  have le : i = k ∨ M.mem i k := ((M.mem_succ _ _).mp iK).elim Or.inr Or.inl
  obtain ⟨j,f,first,suffix,jω,F,endEq,P,Q,J⟩ := split_existing_map iω hk le R
  have redQ := reduced_join_suffix jω F Q J redR
  have spacing : M.mem M.empty j → ¬CanCancel M opp m w (M.app suffix M.empty) := by
    intro pos
    have h := (nat_offset_order F M.laws.infinity.1.1 jω).mp pos
    rw [F.start,endEq] at h
    have live : PushAt M opp r u i := firstPush.elim (fun e => (not_self M _ (e ▸ h)).elim) And.right
    have noHere := (push_at_iff R U h eqLeft).mp live
    have same := J.right _ pos
    rw [F.start] at same
    rw [← same]
    exact noHere
  obtain ⟨g,Goff⟩ := nat_offset_exists mω
  obtain ⟨out,joined⟩ := join_maps Goff jω W Q
  have outRed := reduced_join_no_boundary mω jω Goff W Q joined redW redQ spacing
  have U' : FiniteRun M G.carrier opp r (M.app f j) (M.ordered n l) u := endEq.symm ▸ U
  obtain ⟨v,V,vEq⟩ := slice_finite_run jω F J U'
  have run : FiniteRun M G.carrier opp suffix j (M.ordered m w) v := eqLeft ▸ V
  have whole : G.prod (M.ordered n l) (M.ordered k r) = M.app u k :=
    T.eval _ _ _ _ _ ((char _).mpr leftCode) ((char _).mpr rightCode) rfl hk R U
  have small : G.prod (M.ordered m w) (M.ordered j suffix) = M.app v j :=
    T.eval _ _ _ _ _ ((char _).mpr (code_read.mpr ⟨mω,W,redW⟩))
      ((char _).mpr (code_read.mpr ⟨jω,Q,redQ⟩)) rfl jω Q run
  have finalEq := (vEq j ((M.mem_succ _ _).mpr (.inr rfl))).trans (congrArg (M.app u) endEq)
  exact ⟨u,i,m,w,j,f,first,suffix,g,out,U,iK,no,firstPush,mω,W,pre,redW,eqLeft,jω,F,endEq,P,Q,J,redQ,
    Goff,joined,outRed,whole.trans (finalEq.symm.trans (small.symm.trans
      (product_read_reduced_join char T mω jω Goff W Q redW redQ joined outRed)))⟩

end IU16410.FreeWord
