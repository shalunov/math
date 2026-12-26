import IU1712Legal
/-! Each internal edge set can be tested as an external constant Boolean
matrix. This only gives pointwise coordinates. It gives no closure of
the ground under sets defined from such matrices. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2200000
noncomputable section
universe u
namespace IU1712.Code
open IUActualGroundForcing MixedBV.Ground ZFSet
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  {r v : Cardinal.{u}} {m : Arrow} {l : Levels r}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage r
local notation "Mtx" => BooleanSimpleGraph B V
local notation "L" => ord r.ord
local notation "tag" => atOrd r.ord
local notation "N" => extension S.forcing G


theorem finite_range_mem {U : ZFSet.{u}} (fr : FiniteFrame U) {I : Type u} [Finite I]
    (f : I → ZFSet.{u}) (inside : ∀ i, f i ∈ U) : ZFSet.range f ∈ U := by
  have lemma' (X : Set ZFSet.{u}) (fin : X.Finite) (sub : ∀ t ∈ X, t ∈ U) :
      ∃ T ∈ U, ∀ x, x ∈ T ↔ x ∈ X := by
    induction X,fin using Set.Finite.induction_on with
    | empty => exact ⟨_,fr.empty,fun x => iff_of_false (notMem_empty x) id⟩
    | @insert a X _ _ ih =>
      obtain ⟨T,hT,k⟩ := ih fun t ht => sub _ (.inr ht)
      refine ⟨_,fr.add (sub _ (.inl rfl)) hT,fun x => ?_⟩
      rw [mem_insert_iff,k,Set.mem_insert_iff]
  obtain ⟨T,hT,k⟩ := lemma' _ (Set.finite_range f) (by rintro _ ⟨i,rfl⟩; exact inside i)
  have eq : ZFSet.range f = T := ZFSet.ext fun x => ZFSet.mem_range.trans (k x).symm
  exact eq.symm ▸ hT

theorem von_lt {i j : ℕ} (h : i < j) : von.{u} i ∈ von j := by
  induction j with
  | zero => exact (Nat.not_lt_zero i h).elim
  | succ j ih =>
    rw [von_succ,mem_insert_iff]
    rcases (Nat.le_of_lt_succ h).eq_or_lt with e|l
    · exact .inl (congrArg _ e)
    · exact .inr (ih l)

theorem von_inj : Function.Injective von.{u} := by
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (ZFSet.mem_irrefl _ (e ▸ von_lt.{u} h)).elim
  · exact h
  · exact (ZFSet.mem_irrefl _ (e.symm ▸ von_lt.{u} h)).elim

theorem finite_into {U : ZFSet.{u}} (fr : FiniteFrame U) {I : Type u} [Fintype I]
    (f : I → ZFSet.{u}) (inj : Function.Injective f) (inside : ∀ i, f i ∈ U) :
    ∃ n ∈ omega, Into U (ZFSet.range f) n := by
  let g := Fintype.equivFin I
  let b (i : I) := von.{u} (g i).val
  have bi : Function.Injective b := fun _ _ e => g.injective (Fin.ext (von_inj e))
  let R (i : I) := ZFSet.pair (f i) (b i)
  refine ⟨_,von_mem (Fintype.card I),_,finite_range_mem fr R
    (fun i => fr.pairs (inside i) (fr.nat _)),?_,?_⟩
  · intro x _ y _ z _ t _ p q
    obtain ⟨i,a⟩ := ZFSet.mem_range.mp p
    obtain ⟨j,c⟩ := ZFSet.mem_range.mp q
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp a
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp c
    exact inj.eq_iff.trans bi.eq_iff.symm
  · intro x hx
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hx
    exact ⟨_,von_lt (g i).isLt,ZFSet.mem_range_self i⟩

variable {D : ZFSet.{u}} (hG : Generic S.forcing G)

def testGraph (P : Type u) [Preorder P] (d : Shape L D) :
    BooleanSimpleGraph (PosetRO P) V where
  bit i j := if ZFSet.pair (tag i) (tag j) ∈ D then ⊤ else ⊥
  symm i j := if_congr ⟨fun e => (d.2 _ (listed _ i) _ (listed _ j) e).2,
    fun e => (d.2 _ (listed _ j) _ (listed _ i) e).2⟩ rfl rfl
  loopless i := ite_eq_right fun e => (d.2 _ (listed _ i) _ (listed _ i) e).1 rfl

theorem testCap (fr : FiniteFrame N) (hl : L ∈ N) (d : Shape L D)
    (c : Cap N L L D) (l : Levels r) : Capped l (testGraph P d) := by
  apply (capped_iff _ _).mpr
  intro x p
  obtain ⟨a,ha,R,_,k,step⟩ := c _ (listed _ x)
  obtain ⟨i,rfl⟩ := (Stage.ordinal_elements _ _).mp ha
  let b := i.toOrd.val
  have small := Cardinal.lt_ord.mp i.toOrd.property
  obtain ⟨e⟩ : Nonempty (b.card.ord.ToType ≃ b.ToType) :=
    Cardinal.eq.mp ((mk_ord_toType _).trans (mk_toType _).symm)
  let f (j : b.card.ord.ToType) (y : V) : B :=
    if ZFSet.pair (tag y) (atOrd b (e j)) ∈ R then ⊤ else ⊥
  refine ⟨p,le_rfl,b.card,small,f,?_,?_⟩
  · intro j y z ne
    unfold f
    split
    · rename_i hy
      split
      · rename_i hz
        have ht := fr.down (fr.down hl ha) (show atOrd b (e j) ∈ ord b from listed _ _)
        exact (ne (listed_inj _ ((k _ (fr.down hl (listed _ y)) _ ht _ (fr.down hl (listed _ z))
          _ ht hy hz).mpr rfl))).elim
      · exact disjoint_bot_right
    · exact disjoint_bot_left
  · intro y
    simp only [testGraph]
    split
    · rename_i edge
      obtain ⟨z,hz,kz⟩ := step _ (listed _ y) edge
      obtain ⟨j,rfl⟩ := (Stage.ordinal_elements b _).mp hz
      refine le_iSup_of_le (e.symm j) ?_
      change ZFSet.pair (tag y) (atOrd b j) ∈ R at kz
      simp only [f,e.apply_symm_apply,ite_eq_left kz,le_top]
    · rw [inf_bot_eq]
      exact bot_le

theorem testForest (fr : FiniteFrame N) (hl : L ∈ N) (d : Shape L D)
    (ac : Leaves N omega L D) : Wood.Acyclic (testGraph P d) ⊤ := by
  intro T ne
  let f (i : T) := tag i.val
  have hi : Function.Injective f := fun _ _ e => Subtype.ext (listed_inj _ e)
  have inside (i : T) := fr.down hl (listed _ i.val)
  obtain ⟨v,hv⟩ := ne
  have sub : ∀ x ∈ ZFSet.range f, x ∈ L := by
    intro x hx
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hx
    exact listed _ i.val
  obtain ⟨x,hx,k⟩ := ac _ (finite_range_mem fr f inside) sub (finite_into fr f hi inside)
    ⟨_,ZFSet.mem_range_self ⟨v,hv⟩,rfl⟩
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hx
  refine le_iSup_of_le i (le_iInf fun y => le_iInf fun z => le_iInf fun ne => ?_)
  by_cases a : ZFSet.pair (f i) (f y) ∈ D
  · have b : ZFSet.pair (f i) (f z) ∉ D := fun e => ne (hi
      (k _ (ZFSet.mem_range_self y) _ (ZFSet.mem_range_self z) a e))
    simp [testGraph,f] at b ⊢
    simp [b]
  · simp [testGraph,f] at a ⊢
    simp [a]

theorem presentAll (fr : FiniteFrame N) (hl : L ∈ N) (l : Levels r) (m : Arrow) :
    Present hG l m := by
  intro D _ d
  refine ⟨testGraph P d.1,?_,?_⟩
  · have c := testCap fr hl d.1 d.2.1 l
    cases m
    · exact c
    · exact c
    · exact ⟨c,testForest fr hl d.1 d.2.2⟩
  · intro i j
    simp only [testGraph]
    split
    · rename_i e
      exact iff_of_true e (S.generic hG).point.top
    · rename_i e
      exact iff_of_false e (S.generic hG).point.proper

end IU1712.Code
end
