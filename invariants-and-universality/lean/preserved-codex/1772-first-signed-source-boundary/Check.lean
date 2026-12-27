import IU1772CoverageProduct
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

/-! Source analysis on the literal product over S ∪ {i}. The signed
coordinate is the first successor only. The final clause illustrates
the precise limitation of unrestricted preparation names. -/

variable {S : ZFSet.{u}}

example (B : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (h : Hyp M D L) (hv : V ∈ M) (scale : Scale M D L V)
    (hs : S ∈ M) (sub : S ⊆ D) (hi : i ∈ D) (out : i ∉ S) :
    ∃ T E J X Y, ∃ d : Data M D L V T E J X Y, ∃ J' n t e,
      Table M D L V S T E J' ∧ Labels L V T E i n t e ∧
      D ∈ n ∧ Regular M n ∧ Next M n t ∧ Next M t e ∧
      ∃ hn : n ∈ M, ∃ ht : t ∈ M, ∃ Y', ∃ hy : Pow M (prod t t) Y',
        let P := d.bank.site hi
        let Q := firstOrder d.space hn ht hy
        let A := together d.space P Q
        let rawSet := raw M A.carrier n t e
        books M rawSet t ∈ M ∧ (∅ : ZFSet.{u}) ∈ books M rawSet t ∧
        ∀ K ∈ books M rawSet t, ∀ N : Code P,
          let H := heights P B ht N
          ∃ hk : K ∈ M, ∃ hh : H ∈ M,
          let s := stageInput d.space P Q hn ht hk hh
          let b := joined d.bank hs sub hi out s.next
          let full := b.forcing
          (∃ p, p ∈ full.carrier) ∧ s.Sources ∈ M ∧
          ∃ Z : Code s.next, ∃ R L' : Code A, ∃ W : Code P,
          ∃ Z₁ R₁ L₁ W₁ X₁ : Code full,
            ReadsTable s.next s.TagEvents Z ∧
            ReadsTable A (request M t A.carrier K) R ∧ ReadsTable A (host M t A.carrier) L' ∧
            ReadsTable P (trimTable M P.carrier n t e) W ∧
            ReadsTable full (atSite t full.carrier i s.next.carrier s.Sources) X₁ ∧
            ∀ G : Set full.Conditions, Generic full G →
              let Gs := decoded d.bank hs sub hi out s.next G
              let Ga := s.prefixFilter Gs
              let Gp := front d.space P Q Ga
              Generic s.next Gs ∧ Generic A Ga ∧ Generic P Gp ∧
              Generic Q (back d.space P Q Ga) ∧
              Z₁.get G = Z.get Gs ∧ R₁.get G = R.get Ga ∧ L₁.get G = L'.get Ga ∧
              W₁.get G = W.get Gp ∧ TrimRead P Gp n t e (W₁.get G) ∧
              LockedIntersections M n t e (W₁.get G) ∧
              X₁.get G = imageDomain t (Z₁.get G) ∧ TargetPartition t (Z₁.get G) ∧
              InducedPartial t (Z₁.get G) (R₁.get G) (L₁.get G) ∧
              (∀ x ∈ t, x ∉ X₁.get G ↔
                ∃ r ∈ Gs, ∀ p f, pair p f ∈ s.next.carrier →
                  pair (pair p f) r.val ∈ s.next.orderCode → ¬ Uses t ∅ x f) ∧
              (∀ x ∈ t, x ∉ X₁.get G →
                (K ≠ ∅ ∧ SignFailure d.space P hn ht hy H Ga x K) ∨
                ((∃ p ∈ Gp, ∃ a ∈ M, a ⊆ t ∧ SmallIn M n a ∧ BoundedBelow P n t H x a p) ∧
                  NarrowTraces M (extension P Gp) n t (N.get Gp) x ∧
                  ¬ RisingTraces M (extension P Gp) n t (N.get Gp) x)) ∧
              (N = Code.old B P (empty_mem d.space ht) →
                X₁.get G = ∅ ∧ X₁.get G ≠ t ∧ part t t (Z₁.get G) = ∅ ∧
                ∀ z ∈ t, outside t z ∈ Z₁.get G) :=
  source_boundary B down h hv scale hs sub hi out

#check Inputs.missed_iff
#print axioms Inputs.missed_iff
#check Inputs.source_name
#print axioms Inputs.source_name
#check source_step
#print axioms source_step
#check failure_witness
#print axioms failure_witness
#check finite_settle
#print axioms finite_settle
#check small_excludes_increasing
#print axioms small_excludes_increasing
#check shift_interval
#print axioms shift_interval
#check small_union
#print axioms small_union
#check grow_all
#print axioms grow_all
#check source_alternative
#print axioms source_alternative
#check all_outside
#print axioms all_outside
#check old_intersections
#print axioms old_intersections
#check row_names
#print axioms row_names
#check source_boundary
#print axioms source_boundary

end MixedBV.Ground.Relative.Native.Signed
end
