import IU1772ResolveProduct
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
/- The full product over S and the first signed successor at i.
The conclusion quantifies over arbitrary names for the sequence.
Only the last implication needs the successor trace property. -/

variable {S : ZFSet.{u}}

example (B : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (h : Hyp M D L) (hv : V ∈ M) (scale : Scale M D L V)
    (hs : S ∈ M) (sub : S ⊆ D) (hi : i ∈ D) (out : i ∉ S) :
    ∃ T E J X Y, ∃ d : Data M D L V T E J X Y, ∃ J' n t e,
      Table M D L V S T E J' ∧
      ∃ lab : Labels L V T E i n t e,
      D ∈ n ∧ Regular M n ∧ Next M n t ∧ Next M t e ∧
      ∃ hn : n ∈ M, ∃ ht : t ∈ M, ∃ Y', ∃ hy : Pow M (prod t t) Y',
        let U := upper d lab
        let P := d.bank.site hi
        let Q := firstOrder d.space hn ht hy
        let A := together d.space P Q
        let rawSet := raw M A.carrier n t e
        Regular M t ∧ ClosedAt U t ∧ ClosedAt P n ∧ ClosedAt A n ∧
        (∃ f ∈ M, Positions M n t f) ∧
        books M rawSet t ∈ M ∧ (∅ : ZFSet.{u}) ∈ books M rawSet t ∧
        ∀ K ∈ books M rawSet t, ∀ N : Code P,
          let H := heights P B ht N
          ∃ hk : K ∈ M, ∃ hh : H ∈ M,
          let s := stageInput d.space P Q hn ht hk hh
          let b := joined d.bank hs sub hi out s.next
          let full := b.forcing
          (∃ p, p ∈ full.carrier) ∧ s.Sources ∈ M ∧
          (∀ x ∈ t, ∀ G, ¬ SignFailure d.space P hn ht hy H G x K) ∧
          (∀ x ∈ t, ∀ g ∈ support M n t ∅, ∀ p : A.Conditions,
            Legal A.carrier A.orderCode M (lifted d.space P Q n t H)
              (request M t A.carrier K) (host M t A.carrier) t ∅ p.val g →
            ∃ q, A.le q p ∧ Settled M A.carrier A.orderCode
              (request M t A.carrier K) t ∅ x g q.val) ∧
          ∃ Z : Code s.next, ∃ R L' : Code A, ∃ W : Code P,
          ∃ Z₁ R₁ L₁ W₁ X₁ F₁ : Code full,
            ReadsTable s.next s.TagEvents Z ∧
            ReadsTable A (request M t A.carrier K) R ∧ ReadsTable A (host M t A.carrier) L' ∧
            ReadsTable P (trimTable M P.carrier n t e) W ∧
            ReadsTable full (atSite t full.carrier i s.next.carrier s.Sources) X₁ ∧
            ∀ G : Set full.Conditions, Generic full G →
              let Gs := decoded d.bank hs sub hi out s.next G
              let Ga := s.prefixFilter Gs
              let Gp := front d.space P Q Ga
              let Gu := upperFilter P U Gp
              let Nu := extension U Gu
              let Np := extension P Gp
              Generic s.next Gs ∧ Generic A Ga ∧ Generic P Gp ∧
              Generic Q (back d.space P Q Ga) ∧
              Z₁.get G = Z.get Gs ∧ R₁.get G = R.get Ga ∧ L₁.get G = L'.get Ga ∧
              W₁.get G = W.get Gp ∧ TrimRead P Gp n t e (W₁.get G) ∧
              LockedIntersections M n t e (W₁.get G) ∧
              GroundHits M n t e (W₁.get G) ∧
              Generic U Gu ∧ NoShort M Nu t ∧ Regular Nu t ∧ Regular Nu n ∧
              TrueTrims Nu n t e (W₁.get G) ∧ HitsClubs M Nu n t e (W₁.get G) ∧
              NoShort M Np n ∧ Regular Np n ∧ TrueTrims Np n t e (W₁.get G) ∧
              NoShort M (extension A Ga) n ∧
              F₁.get G = part t t (Z₁.get G) ∧
              X₁.get G = imageDomain t (Z₁.get G) ∧ TargetPartition t (Z₁.get G) ∧
              InducedPartial t (Z₁.get G) (R₁.get G) (L₁.get G) ∧
              (∀ x ∈ t, x ∉ X₁.get G →
                NarrowTraces M Np n t (N.get Gp) x ∧ ¬ RisingTraces M Np n t (N.get Gp) x) ∧
              (Successors Np t (N.get Gp) →
                X₁.get G = t ∧ Injects t t (F₁.get G) ∧
                ∀ x y z w, pair x z ∈ F₁.get G → pair y w ∈ F₁.get G →
                  (pair x y ∈ R₁.get G ↔ pair z w ∈ L₁.get G) ∧
                  (pair x y ∉ R₁.get G ↔ pair z w ∉ L₁.get G))  := source_decisions B down h hv scale hs sub hi out

#check @source_decisions
#print axioms recursive
#print axioms regular_sum
#print axioms successor_regular
#print axioms prefix_closed
#print axioms prefix_settle
#print axioms no_sign_failure
#print axioms ground_hits
#print axioms upper_generic
#print axioms fusion_limit
#print axioms old_clubs
#print axioms above
#print axioms no_short
#print axioms positions
#print axioms rising
#print axioms map_name
#print axioms source_decisions
end Fusion
end MixedBV.Ground.Relative.Native.Signed
end
