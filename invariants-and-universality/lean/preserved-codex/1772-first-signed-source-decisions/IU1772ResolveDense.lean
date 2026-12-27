import IU1772ResolveSite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}


namespace Fusion
variable {d h l s Z I B₀ : ZFSet.{u}}

/-! Every ground short list of dense sets is met below an arbitrary
starting condition. The chosen sequence and its initial segments are
in M. The filter never enters the recursion. -/

def Through (C O p R i f y : ZFSet.{u}) :=
  pair y p ∈ O ∧ pair i y ∈ R ∧
    ∀ j ∈ i, ∀ x ∈ C, pair j x ∈ f → pair y x ∈ O

theorem through_defined (W : Space M) (hi : I ∈ M) (hp : p ∈ P.carrier) (hr : R ∈ M) :
    Defined M I P.carrier (Through P.carrier P.orderCode p R) := by
  intro X hx
  have v := ((two P.carrier_mem P.order_mem).cons hr).cons (W.down P.carrier_mem hp)
  exact relation W (W.prod hi hx) P.carrier_mem v _
    (splitTest W Slot.new.up (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) i f =>
      Through P.carrier P.orderCode p R i f w.1)
      ((Test.edge W Slot.new.up.up (parameter v 0).up.up.up.up (parameter v 3).up.up.up.up).and
        ((Test.edge W Slot.new.up Slot.new.up.up (parameter v 1).up.up.up.up).and
          (Test.every W Slot.new.up (Test.every W (parameter v 2).up.up.up.up.up
            ((Test.edge W Slot.new.up Slot.new Slot.new.up.up).imp
              (Test.edge W Slot.new.up.up.up.up Slot.new (parameter v 3).up.up.up.up.up.up)))))))

def DenseList (P : InternalForcing M) (I R : ZFSet.{u}) :=
  ∀ i ∈ I, ∀ p : P.Conditions, ∃ q, P.le q p ∧ pair i q.val ∈ R

theorem lower (closed : ClosedAt P n) (o : OrdinalSet n) (hi : I ∈ n)
    (p : P.Conditions) (fm : f ∈ M)
    (g : Governed I P.carrier f (Through P.carrier P.orderCode p.val R)) :
    ∃ q, P.le q p ∧ ∀ i ∈ I, ∀ z ∈ P.carrier, pair i z ∈ f → pair q.val z ∈ P.orderCode := by
  by_cases non : ∃ i, i ∈ I
  case neg => exact ⟨p,P.refl p,fun i h => (non ⟨i,h⟩).elim⟩
  have points (j : El I) : ∃ z : P.Conditions, pair j.val z.val ∈ f := by
    obtain ⟨z,k,_⟩ := g.1.2 _ j.property
    exact ⟨⟨z,(pair_mem_prod.mp (g.1.1 k)).2⟩,k⟩
  choose v h using points
  have enc : Encoded M (fun j => (v j).val) :=
    ⟨f,fm,fun j _ => ⟨fun k => (g.1.2 _ j.property).unique k (h j),fun eq => eq.symm ▸ h j⟩⟩
  have le (i j : El I) (l : j.val ∈ i.val) : P.le (v i) (v j) :=
    (g.2 _ i.property _ (h i)).2.2 _ l _ (v j).property
      (part_pair.mpr ⟨h j,l,(v j).property⟩)
  have cmp (i j : El I) : P.le (v i) (v j) ∨ P.le (v j) (v i) := by
    rcases (o.sub hi).2.2 _ i.property _ j.property with k|k|k
    · exact .inr (le j i k)
    · rw [show i = j from Subtype.ext k]
      exact .inl (P.refl _)
    exact .inl (le i j k)
  obtain ⟨q,l⟩ := closed _ hi v enc cmp
  obtain ⟨j,hj⟩ := non
  let j' : El I := ⟨j,hj⟩
  refine ⟨q,P.trans (l j') (g.2 j hj _ (h j')).1,?_⟩
  intro i m z _ k
  rw [(g.1.2 i m).unique k (h ⟨i,m⟩)]
  exact l ⟨i,m⟩

theorem meet_list (W : Space M) (hn : n ∈ M) (o : OrdinalSet n)
    (idx : Indexed M P.carrier) (closed : ClosedAt P n) (hi : I ∈ n)
    (rm : R ∈ M) (dense : DenseList P I R) (p : P.Conditions) :
    ∃ f ∈ M, Governed I P.carrier f (Through P.carrier P.orderCode p.val R) ∧
      ∃ q, P.le q p ∧ ∀ i ∈ I, ∃ z : P.Conditions, pair i z.val ∈ f ∧
        pair i z.val ∈ R ∧ P.le q z := by
  have hm := W.down hn hi
  have step (i) (h : i ∈ I) (g) (gm : g ∈ M)
      (k : Governed i P.carrier g (Through P.carrier P.orderCode p.val R)) :
      ∃ z ∈ P.carrier, Through P.carrier P.orderCode p.val R i g z := by
    obtain ⟨r,l,old⟩ := lower closed o (o.1 _ hi _ h) p gm k
    obtain ⟨s,sr,rs⟩ := dense _ h r
    exact ⟨_,s.property,P.trans sr l,rs,fun j hj x hx e =>
      P.trans (r := ⟨x,hx⟩) sr (old j hj _ hx e)⟩
  obtain ⟨f,fm,g⟩ := recursive W hm (o.sub hi) idx (through_defined W hm p.property rm) step
  obtain ⟨q,l,k⟩ := lower closed o hi p fm g
  refine ⟨f,fm,g,q,l,?_⟩
  intro i m
  obtain ⟨z,e,_⟩ := g.1.2 _ m
  have hz := (pair_mem_prod.mp (g.1.1 e)).2
  exact ⟨⟨z,hz⟩,e,(g.2 _ m _ e).2.1,k _ m z hz e⟩

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
