import MaskInduction1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {G H : GroupCode M} {x y z p q n m i j a b D L F K : M.obj}
variable {v s l r u w A B C : M.obj}

theorem laws_via_pairs (g : Satisfies G L) (h : Abelian H)
    (c : ∀ y, M.mem y H.carrier → ∃ x F K D, Coupled G H x y F K D) : Satisfies H L := by
  intro n v s w hn hv hs a l x ha hl t p
  have one (i) (hi : M.mem i M.omega) : Mask H n v l (M.singleton i) := by
    obtain ⟨_,_,_,_,sync⟩ := c _ (ha.2 _ hi).1
    exact mask_singleton g w hn hv hs ha hl t i sync
  obtain ⟨i,hi,u⟩ := finite_variables hn hv
  obtain ⟨r,m,e,k⟩ := masks h hn hv hl one i hi
  have q := map_unique m hl (fun _ hj => (k _ hj).1 (u _ hj))
  subst r
  obtain ⟨z,_,f⟩ := word_value_unique H hn hl
  exact (f _ p).trans (f _ e).symm

def ExponentVariety (M : ZFCModel.{0}) (L p : M.obj) :=
  ∀ H : GroupCode M, Abelian H → Killed H p → Satisfies H L

theorem FirstReturn.identities (u : FirstReturn G x F p) (g : Satisfies G L) :
    ExponentVariety M L p := by
  intro H h k
  apply laws_via_pairs g h
  intro y hy
  obtain ⟨K,v,e⟩ := k _ hy
  exact ⟨_,_,_,_,u.couple v e⟩

theorem boolean_period (M : ZFCModel.{0}) :
    ∃ G : GroupCode M, ∃ x F, FirstReturn G x F M.two := by
  obtain ⟨G,_,m,n,k⟩ := boolean_coefficient M
  obtain ⟨F,u⟩ := powers G m
  refine ⟨G,_,F,u,n,two_nat M,succ_ne _ _,?_,?_⟩
  · have e := u.step M.one (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
    rw [u.first,k _ m] at e
    exact e
  rintro i hi ⟨nz,y,K,ny,v,e⟩
  obtain rfl := (two_cases hi).resolve_left nz
  exact ny (v.first.symm.trans e)

theorem exponent_choice {L} (h : NontrivialSystem M L) :
    ∃ p, NatPrime M p ∧ ExponentVariety M L p ∧ ∃ G : GroupCode M, ∃ x F, FirstReturn G x F p := by
  obtain ⟨_,G,g,x,hx,n⟩ := h
  rcases select_period G with ⟨y,F,p,u⟩|bad
  · exact ⟨p,u.prime,u.identities g,G,y,F,u⟩
  obtain ⟨F,u⟩ := powers G hx
  refine ⟨M.two,prime_two M,?_,boolean_period M⟩
  intro H a _
  apply laws_via_pairs g a
  intro y hy
  obtain ⟨K,v⟩ := powers H hy
  exact ⟨x,F,K,_,aperiodic_pair u n bad v⟩

end IU1796.Lower
