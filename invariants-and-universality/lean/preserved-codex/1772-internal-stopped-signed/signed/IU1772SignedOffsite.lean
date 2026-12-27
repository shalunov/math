import IU1772SignedSplice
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

theorem first_off_selection (B : GroundZF M) (d : Data M D L V T E J X Y)
    (hs : S ∈ M) (sub : S ⊆ D) (hi : i ∈ D) (out : i ∉ S) :
    ∃ J' n t e, Table M D L V S T E J' ∧ Labels L V T E i n t e ∧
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
      ∀ K ∈ books M rawSet t, ∀ H ∈ Z,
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
            ReflexiveGraph t (guestName.get Ga) ∧
            (∀ x ∈ t, ∀ y ∈ t, x ∈ y → (pair x y ∈ guestName.get Ga ↔
              ∃ p ∈ Ga, pair (pair x y) (pair p.val ∅) ∈ K)) ∧
            (∀ a ∈ prod t t, (∃ p ∈ Ga, Force A p (memArgs A a guestName) (.mem 0 1)) ↔
              a ∈ guestName.get Ga) ∧
            (∀ x ∈ t, ∀ y ∈ t, ∀ z ∈ t, ∀ w ∈ t,
              (∃ p ∈ Ga, Two M A.carrier A.orderCode (request M t A.carrier K)
                (host M t A.carrier) t p.val (image x z) (image y w)) ↔
                (x = y ↔ z = w) ∧ (pair x y ∈ guestName.get Ga ↔ pair z w ∈ hostName.get Ga)) := by
  obtain ⟨J',hj',k⟩ := d.space.selected d.dom d.bound d.table.tau.1 d.table.tau.2.1 hs
  have tbl : Table M D L V S T E J' := ⟨d.table.tau,d.table.eta,hj',k⟩
  obtain ⟨n,t,e,l⟩ := d.labels hi
  obtain ⟨dn,r,nt,te⟩ := d.true_labels hi l
  have ho := r.1.1.sub dn
  have hn := d.space.down d.bound l.1
  have ht := d.space.down d.bound l.2.1
  have he := d.space.down d.bound l.2.2.1
  have it := nt.2.1.1.1 _ nt.1 _ (r.1.1.1 _ dn _ hi)
  have m := empty_mem d.space d.dom
  obtain ⟨Y',hy⟩ := d.space.power (d.space.prod ht ht)
  let P := d.bank.site hi
  let Q := firstOrder d.space hn ht hy
  let A := together d.space P Q
  obtain ⟨Z,hz⟩ := d.space.power (d.space.prod (d.space.prod ht ht) P.carrier_mem)
  have hm := raw_mem d.space A.carrier_mem hn ht he
  refine ⟨J',n,t,e,tbl,l,dn,r,nt,te,empty_stage te.2.1.1 te.1,hn,ht,Y',Z,hy,hz,
    trimmed_name B P hn ht m,hm,books_mem d.space hm ht,empty_book d.space ht,?_⟩
  intro K k H h
  have hk := (books_iff.mp k).2.1
  obtain ⟨hh,sh⟩ := (hz.2 H).mp h
  let s := stageInput d.space P Q hn ht hk hh
  let b := joined d.bank hs sub hi out s.next
  obtain ⟨_,_,_,_,rest⟩ :=
    stage_read d.space B P Q hn ht hk hh sh d.dom ho dn hi
  have a : vacant ∈ P.carrier := (d.site_iff hi l).mpr (d.vacancies hi l).1
  have p : pair vacant (pair ∅ ∅) ∈ A.carrier := pair_mem_prod.mpr ⟨a,first_empty hy m ho dn⟩
  obtain ⟨u,v,vu,uv⟩ := s.strict d.dom ho dn hi p it
  have old (j) (hj : j ∈ S) : pair j vacant ∈ Data.choices M D L V T E X Y := by
    obtain ⟨_,_,_,l⟩ := d.labels (sub hj)
    exact (d.choice_iff (sub hj) l).mpr (d.vacancies (sub hj) l).1
  have hg := splice_mem d.bank hs sub hi out s.next (fiber_iff.mp a).1 old u
  obtain ⟨_,gr,hr,_,_,_,read⟩ := rest
  refine ⟨hk,hh,⟨⟨_,u⟩,⟨_,v⟩,vu,uv⟩,⟨_,hg⟩,
    fun _ hj _ => old_carrier d.bank hs sub hi out s.next hj,
    fun _ => new_carrier d.bank hs sub hi out s.next,
    fun _ hx _ hy => new_order d.bank hs sub hi out s.next hx hy,
    ⟨b.factor hs (old_in i)⟩,_,_,gr,hr,?_⟩
  intro G g
  have gs := decoded_generic d.bank hs sub hi out s.next g
  have ga := s.generic gs
  obtain ⟨f,y,w,_,c,_,z,_⟩ := read _ ga
  exact ⟨b.project_generic hs (old_in i) g,gs,ga,f,y,w,c,z⟩

end MixedBV.Ground.Relative.Native.Signed
end
