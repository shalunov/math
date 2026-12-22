module
public import TropicalProjectionWalls15
public import StrictCharacterBasis14
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix
namespace EAC.ResultI.StrictCone
open Count.HP.Path.Relative
variable {n d r k:ℕ} {W:Set (Point n)}

theorem character_generic_weight (hc:ClosedG W) (hi:Irred W) (low:AtLeast W Prod.snd d)
    (up:¬AtLeast W Prod.snd (d+1)) (P:Rows k n) (pi:Indep P)
    (dom:Dominant W (fun p=>monMap P p.2)):
    ∃v∈Trop W,realRows P v∈genericRates k := by
  classical
  obtain ⟨D,dd,s⟩:=extend_character_basis hc hi low up P dom
  choose s hs using s
  have inj:Function.Injective s:=by
    intro i j eq
    have row:P i=P j:=(hs i).symm.trans ((congrArg D eq).trans (hs j))
    let Y:Vec k:=Pi.single i 1
    obtain ⟨u,hu⟩:=pi Y
    by_contra ne
    have hz:lin (P i) u=lin (P j) u:=congrArg (fun b=>lin b u) row
    rw [show lin (P i) u=Y i from congrFun hu i,
      show lin (P j) u=Y j from congrFun hu j] at hz
    simp [Y,Pi.single_apply,ne,Ne.symm ne] at hz
  obtain ⟨b,hb⟩:=(dense_genericRates k).nonempty
  let y:=Function.extend s b (fun _=>0)
  obtain ⟨v,vt,ve⟩:=show y∈realRows D '' Trop W from tropical_character_surjective hc hi up D dd ▸ mem_univ y
  have goal:realRows P v=b:=by
    funext j
    rw [realRows_coord,←hs j,←realRows_coord]
    exact (congrFun ve (s j)).trans (inj.extend_apply _ _ j)
  exact ⟨v,vt,goal ▸ hb⟩

theorem rowCompose_mem {K:Type} [Field K] [Algebra ℂ K] {q:(Point n→ℂ)→ₐ[ℂ]K}
    (hc:ClosedG W) (hq:Generic W q) (P:Rows k n) (A:IntermediateField ℂ K)
    (inc:∀i,(genericCharacter hc hq).val (P i)∈A) (b:Row k) :
    (genericCharacter hc hq).val (rowCompose b P)∈A := by
  let C:Rows 1 k:=fun _=>b
  have eq:(genericCharacter hc hq).val (rowCompose b P)=
        ∏i,((genericCharacter hc hq).val (P i))^(b i):=by
    have m (a:Row n): (genericCharacter hc hq).val a=(genericMon q a:K):=
      (genericCharacter_val hc hq a).trans (genericMon_val hq hc _).symm
    simp only [m]
    change (totalField q).val (genericMon q ((C*P) 0))=∏i,(totalField q).val (genericMon q (P i))^(C 0 i)
    rw [genericMon_comp hq hc P C 0,map_prod]
    simp only [map_zpow₀]
  rw [eq];exact A.prod_mem fun i _=>A.toSubfield.zpow_mem (inc i) _

def negativeRow (b:Row n) (v:WeightCone n):Row n:=if wt b v<0 then b else -b
theorem wt_negativeRow (b:Row n) (v:WeightCone n) (nz:wt b v≠0):
    wt (negativeRow b v) v<0:=by
  dsimp [negativeRow];split_ifs with h
  · exact h
  · have neg:wt (-b) v= -wt b v:=by simp [wt,←Finset.sum_neg_distrib]
    rw [neg];exact neg_neg_of_pos (lt_of_le_of_ne (not_lt.mp h) nz.symm)
theorem nonzero_of_negativeRow {b:Row n} {v w:WeightCone n}
    (hw:wt (negativeRow b v) w≤ -1): wt b w≠0:=by
  intro zero
  have neg:wt (-b) w = -wt b w:=by simp [wt,←Finset.sum_neg_distrib]
  dsimp [negativeRow] at hw;split_ifs at hw <;> simp_all <;> linarith
theorem negativeRow_mem {K:Type} [Field K] [Algebra ℂ K] (t:CharacterValue K n) (A:IntermediateField ℂ K)
    (b:Row n) (v:WeightCone n) (hb:t.val b∈A): t.val (negativeRow b v)∈A:=by
  dsimp [negativeRow];split_ifs
  · exact hb
  · have inv:t.val (-b)=(t.val b)⁻¹:=by
      have nz:(t.val b)≠0:=((Group.isUnit (Multiplicative.ofAdd b)).map t).ne_zero
      apply (mul_right_inj' nz).mp
      change t (Multiplicative.ofAdd b)*t (Multiplicative.ofAdd (-b)) = t (Multiplicative.ofAdd b)*(t.val b)⁻¹
      rw [←map_mul,show Multiplicative.ofAdd b*Multiplicative.ofAdd (-b)=1 from add_neg_cancel b,t.map_one]
      exact (mul_inv_cancel₀ nz).symm
    rw [inv];exact A.inv_mem hb

end EAC.ResultI.StrictCone
end
