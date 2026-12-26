import SINSplitWord16410

/-! Restrict a true weighted-word allocation along any actual injective
coded subroster. Every edge keeps its full original piece and weight;
the new numerator contains precisely the selected pieces. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

theorem restrict_allocation {powers lv lv' n k num den alloc f : M.obj}
    (oldMap : M.Map lv n M.omega) (smallMap : M.Map lv' k M.omega)
    (fMap : M.Map f k n) (finj : M.InjOn f k)
    (sameLevels : ∀ i, M.mem i k → M.app lv' i = M.app lv (M.app f i))
    (A : WordAllocation M powers lv n num den alloc) :
    ∃ num' alloc', (∀ j, M.mem j num' ↔ M.mem j num ∧
      ∃ i p, M.mem i k ∧ M.atPair f i p ∧ M.atPair alloc p j) ∧
      WordAllocation M powers lv' k num' den alloc' := by
  let env := push k (push f (M.env alloc))
  obtain ⟨S,sub⟩ := M.cut num env
    (fun s => ∃ i p, M.mem i (s 1) ∧ M.atPair (s 2) i p ∧ M.atPair (s 3) p (s 0))
    (by sets16410)
  have sRead (j) : M.mem j S ↔ M.mem j num ∧
      ∃ i p, M.mem i k ∧ M.atPair f i p ∧ M.atPair alloc p j := sub j
  obtain ⟨r,hr⟩ := M.relate k S (push f (M.env alloc))
    (fun s => ∃ p, M.atPair (s 2) (s 0) p ∧ M.atPair (s 3) p (s 1))
    (by sets16410)
  change M.Rel k S r (fun i j => ∃ p, M.atPair f i p ∧ M.atPair alloc p j) at hr
  have domain {i j} (p : M.atPair r i j) : M.mem i k ∧ M.mem j S := by
    obtain ⟨x,y,hx,hy,e⟩ := hr.1 _ p
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    exact ⟨hx,hy⟩
  have fiber {i j} (hi : M.mem i k) : M.atPair r i j ↔ M.atPair alloc (M.app f i) j := by
    constructor
    · intro p
      obtain ⟨q,iq,qj⟩ := (hr.2 _ _ hi (domain p).2).mp p
      exact (map_at fMap iq).symm ▸ qj
    · intro p
      have fj := (fMap.2 _ hi).2
      have js := (sRead _).mpr ⟨(A.1 _ _ p).2,i,_,hi,fj,p⟩
      exact (hr.2 _ _ hi js).mpr ⟨_,fj,p⟩
  refine ⟨S,r,sRead,⟨fun _ _ h => domain h,?_ ,?_⟩⟩
  · intro j hj
    obtain ⟨jn,i,p,hi,ip,pj⟩ := (sRead j).mp hj
    obtain ⟨q,hq,old,unq⟩ := A.2.1 j jn
    have pq := unq p (pair_domain fMap ip).2 pj
    have fi : M.app f i = q := (map_at fMap ip).trans pq
    refine ⟨i,hi,(hr.2 _ _ hi hj).mpr ⟨p,ip,pj⟩,?_⟩
    intro w hw rj
    have edge := fiber hw |>.mp rj
    exact finj w i hw hi ((unq _ (fMap.2 _ hw).1 edge).trans fi.symm)
  · intro i w d hi iw wd
    have e := (sameLevels i hi).symm.trans (map_at smallMap iw)
    have ow := e ▸ (oldMap.2 _ (fMap.2 _ hi).1).2
    obtain ⟨B,P,readB,hP,eq⟩ := A.2.2 _ _ _ (fMap.2 _ hi).1 ow wd
    refine ⟨B,P,fun j => ?_,hP,eq⟩
    refine (readB j).trans ⟨?_,?_⟩
    · rintro ⟨jn,p⟩
      have pr := (fiber hi).mpr p
      exact ⟨(domain pr).2,pr⟩
    · exact fun ⟨js,p⟩ => ⟨((sRead j).mp js).1,(fiber hi).mp p⟩

/-- Passing to a subset of the displayed numerator preserves an actual
strict bound with exactly the same denominator. -/
theorem cost_lt_restrict_numerator {a a' b c d : M.obj}
    (sub : M.sub a' a) (h : CostLT M a b c d) : CostLT M a' b c d := by
  obtain ⟨P,Q,hP,hQ,lt,no⟩ := h
  obtain ⟨P',hP'⟩ := M.cartesian a' d
  have le := product_atMost hP' hP (sub_bound sub) (M.refl_bound d)
  exact ⟨P',Q,hP',hQ,ZFCModel.trans le lt,fun x => no (ZFCModel.trans x le)⟩

end IU16410.SINMetric

#print axioms IU16410.SINMetric.restrict_allocation
#print axioms IU16410.SINMetric.cost_lt_restrict_numerator
