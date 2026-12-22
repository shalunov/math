module
public import StrictDiscriminantChart16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Toric16.Blow
variable {d:ℕ}
def high (f:Fin d→ℕ):ℕ:=Finset.univ.sup f
def peak (f:Fin d→ℕ) (m:ℕ):Finset (Fin d):=Finset.univ.filter (fun j=>f j=m)
def score (f:Fin d→ℕ):ℕ:=high f*(d+1)+(peak f (high f)).card
theorem le_high (f:Fin d→ℕ) (i:Fin d):f i≤high f:=Finset.le_sup (f:=f) (Finset.mem_univ i)

theorem update_score (f:Fin d→ℕ) (i:Fin d) (v:ℕ) (lt:v<high f):
    score (Function.update f i v)≤score f ∧
    (f i=high f→score (Function.update f i v)<score f):=by
  classical
  let g:=Function.update f i v
  have le:high g≤high f:=by
    apply Finset.sup_le;intro j _
    by_cases h:j=i
    · subst j;simpa [g] using lt.le
    simpa [g,Function.update_of_ne h] using le_high f j
  rcases le.lt_or_eq with loss|same
  · have n:(peak g (high g)).card≤d:=by simpa using Finset.card_le_univ (peak g (high g))
    have diff:high g*(d+1)+(d+1)≤high f*(d+1):=by
      rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ loss
    have drop:score g<score f:=by unfold score;omega
    exact ⟨drop.le,fun _=>drop⟩
  let A:=peak f (high f)
  have sub:peak g (high g)⊆A.erase i:=by
    intro j hj;have h:g j=high f:=(Finset.mem_filter.mp hj).2.trans same
    have ne:j≠i:=by rintro rfl;exact lt.ne (by simpa [g] using h)
    exact Finset.mem_erase.mpr ⟨ne,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [g,Function.update_of_ne ne] using h⟩⟩
  have num:=Finset.card_le_card sub
  have less: (A.erase i).card≤A.card:=Finset.card_le_card (Finset.erase_subset ..)
  constructor
  · change high g*(d+1)+_≤high f*(d+1)+A.card
    rw [same] at num ⊢;exact Nat.add_le_add_left (num.trans less) _
  intro atmax
  have mem:i∈A:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,atmax⟩
  have decrease:=Finset.card_erase_lt_of_mem mem
  change high g*(d+1)+_ < high f*(d+1)+A.card
  rw [same] at num ⊢;exact Nat.add_lt_add_left (num.trans_lt decrease) _

def cost (a:Fin d→ℤ):ℕ:=score (fun i=>(a i).toNat)+score (fun i=>(-a i).toNat)
def replace (a:Fin d→ℤ) (i j:Fin d):Fin d→ℤ:=Function.update a i (a i+a j)
theorem extreme_drop (a:Fin d→ℤ) (i j:Fin d)
    (pos:0<a i) (neg:a j<0) (atP:(a i).toNat=high (fun l=>(a l).toNat))
    (atN:(-a j).toNat=high (fun l=>(-a l).toNat)):
    cost (replace a i j)<cost a ∧ cost (replace a j i)<cost a:=by
  let v:=a i+a j
  have p:v.toNat<high (fun l=>(a l).toNat):=by rw [←atP];unfold v;omega
  have n:(-v).toNat<high (fun l=>(-a l).toNat):=by rw [←atN];unfold v;omega
  have upd (k:Fin d) (b:ℤ→ℕ):
      (fun l=>b (Function.update a k v l))=Function.update (fun l=>b (a l)) k (b v):=by
    funext l;by_cases eq:l=k <;> simp [Function.update,eq]
  have ip:=update_score (fun l=>(a l).toNat) i v.toNat p
  have iN:=update_score (fun l=>(-a l).toNat) i (-v).toNat n
  have jp:=update_score (fun l=>(a l).toNat) j v.toNat p
  have jN:=update_score (fun l=>(-a l).toNat) j (-v).toNat n
  unfold cost replace
  rw [show a j+a i=v from add_comm ..]
  change score (fun l=>(Function.update a i v l).toNat)+score (fun l=>(-Function.update a i v l).toNat)<_ ∧ _
  rw [upd i Int.toNat,upd i (fun z=>(-z).toNat),upd j Int.toNat,upd j (fun z=>(-z).toNat)]
  exact ⟨Nat.add_lt_add_of_lt_of_le (ip.2 atP) iN.1,Nat.add_lt_add_of_le_of_lt jp.1 (jN.2 atN)⟩

end EAC.ResultI.Toric16.Blow
end
