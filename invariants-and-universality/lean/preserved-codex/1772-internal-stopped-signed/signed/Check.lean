import IU1772SignedPrefix
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}

/-! A first signed successor at any omitted site, together with the
selected stopped coordinates. The bookkeeping and elementary station
problems are deliberately separate from evaluating the first successor. -/

variable {S : ZFSet.{u}}

example (B : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (h : Hyp M D L) (hv : V ∈ M) (scale : Scale M D L V)
    (hs : S ∈ M) (sub : S ⊆ D) (hi : i ∈ D) (out : i ∉ S) :
    ∃ T E J X Y, ∃ d : Data M D L V T E J X Y, ∃ J' n t e, Table M D L V S T E J' ∧ Labels L V T E i n t e ∧
    D ∈ n ∧ Regular M n ∧ Next M n t ∧ Next M t e ∧ (∅ : ZFSet.{u}) ∈ e ∧
    ∃ hn : n ∈ M, ∃ ht : t ∈ M, ∃ Y' Z, ∃ hy : Pow M (prod t t) Y',
      let P := d.bank.site hi
      let Q := firstOrder d.space hn ht hy
      let A := together d.space P Q
      let rawSet := raw M A.carrier n t e
      Pow M (prod (prod t t) P.carrier) Z ∧
      (∃ row : Code P, ReadsTable P (trimmed M P.carrier n t ∅) row ∧
        ∀ {G : Set P.Conditions}, Generic P G → ∀ z ∈ t, z ∈ row.get G ↔
          Cof M z n ∧ ∃ p ∈ G, ReadRows M p.val (fun _ _ _ g => pair ∅ z ∈ g)) ∧
      rawSet ∈ M ∧ books M rawSet t ∈ M ∧ (∅ : ZFSet.{u}) ∈ books M rawSet t ∧
      ∀ K ∈ books M rawSet t, ∀ H₀ : Code P,
        let H := heights P B ht H₀
        H ∈ Z ∧
        ∃ hk : K ∈ M, ∃ hh : H ∈ M,
        let s := stageInput d.space P Q hn ht hk hh
        let b := joined d.bank hs sub hi out s.next
        let full := b.forcing
        (∃ p q : s.next.Conditions, s.next.le q p ∧ ¬ s.next.le p q) ∧
        (∃ p, p ∈ full.carrier) ∧
        (∀ j, ∀ hj : j ∈ S, ∀ x, x ∈ (b.site (old_in i hj)).carrier ↔
          ∃ a ∈ (d.bank.site (sub hj)).carrier, x = pair D a) ∧
        (∀ x, x ∈ (b.site (mem_insert i S)).carrier ↔ ∃ a ∈ s.next.carrier, x = pair i a) ∧
        (∀ x ∈ s.next.carrier, ∀ y ∈ s.next.carrier,
          pair (pair i x) (pair i y) ∈ (b.site (mem_insert i S)).orderCode ↔
            pair x y ∈ s.next.orderCode) ∧
        Nonempty (Node full ≃o Node (b.left hs (old_in i)) × Node (b.right hs)) ∧
        ∃ guestName hostName : Code A, ReadsTable A (request M t A.carrier K) guestName ∧
          ReadsTable A (host M t A.carrier) hostName ∧
          ∀ G : Set full.Conditions, Generic full G →
            let Gs := decoded d.bank hs sub hi out s.next G
            let Ga := s.prefixFilter Gs
            Generic (b.left hs (old_in i)) (b.project hs (old_in i) '' G) ∧
            Generic s.next Gs ∧ Generic A Ga ∧ Generic P (front d.space P Q Ga) ∧
            ReflexiveGraph t (guestName.get Ga) ∧ ReflexiveGraph t (hostName.get Ga) ∧
            (∀ x ∈ t, ∀ z ∈ t,
              (∃ p ∈ Ga, pair p.val {pair ∅ (image x z)} ∈ s.next.carrier) ↔
                x ∈ z ∧ ∃ j ∈ t, Index M n t x j ∧
                  TraceAt (extension P (front d.space P Q Ga)) t (H₀.get (front d.space P Q Ga)) j z) ∧
            (∀ x ∈ t, ∀ y ∈ t, x ∈ y → (pair x y ∈ guestName.get Ga ↔
              ∃ p ∈ Ga, pair (pair x y) (pair p.val ∅) ∈ K)) ∧
            (∀ a ∈ prod t t, (∃ p ∈ Ga, Force A p (memArgs A a guestName) (.mem 0 1)) ↔
              a ∈ guestName.get Ga) ∧
            (∀ x ∈ t, ∀ y ∈ t, ∀ z ∈ t, ∀ w ∈ t,
              (∃ p ∈ Ga, Two M A.carrier A.orderCode (request M t A.carrier K)
                (host M t A.carrier) t p.val (image x z) (image y w)) ↔
                (x = y ↔ z = w) ∧ (pair x y ∈ guestName.get Ga ↔ pair z w ∈ hostName.get Ga)) :=
  signed_prefix B down h hv scale hs sub hi out

#check signed_prefix
#check first_off_selection
#check offsite_image
#check stage_read
#check trace_truth
#check events_read
#check union_graph
#check union_induced
#check Inputs.carrier
#check Inputs.order
#check Inputs.strict
#check Inputs.image_generic
#check Legal.lower
#check raw_image
#check pair_read
#check trimmed_name
#check decoded_generic
#check splice_maps
#check target_iff
#print axioms signed_prefix
end MixedBV.Ground.Relative.Native.Signed
end
