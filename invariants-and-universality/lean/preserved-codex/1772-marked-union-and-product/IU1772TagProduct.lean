import IU1772TagLift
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
variable {P : InternalForcing M}

/-! One continued site at its first signed successor, spliced with
the selected preparations. All three name values are also represented
in the extension by the tagged product itself. -/

variable {S : ZFSet.{u}}

theorem marked_product (B : GroundZF M)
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
        ∀ K ∈ books M rawSet t, ∀ H₀ : Code P,
          let H := heights P B ht H₀
          ∃ hk : K ∈ M, ∃ hh : H ∈ M,
          let s := stageInput d.space P Q hn ht hk hh
          let b := joined d.bank hs sub hi out s.next
          let full := b.forcing
          (∃ p, p ∈ full.carrier) ∧
          s.TagEvents ∈ M ∧ s.TagEvents ⊆ prod (letters t) s.next.carrier ∧
          (∀ z ∈ t, s.markedAt z ∈ M ∧ s.markedAt z ⊆ s.next.carrier ∧
            ∀ r : s.next.Conditions, ∃ v, s.next.le v r ∧ v.val ∈ s.markedAt z) ∧
          ∃ Z : Code s.next, ∃ R L' : Code A, ∃ Z₁ R₁ L₁ : Code full,
            ReadsTable s.next s.TagEvents Z ∧
            ReadsTable A (request M t A.carrier K) R ∧ ReadsTable A (host M t A.carrier) L' ∧
            ∀ G : Set full.Conditions, Generic full G →
              let Gs := decoded d.bank hs sub hi out s.next G
              let Ga := s.prefixFilter Gs
              let Gp := front d.space P Q Ga
              let Gq := back d.space P Q Ga
              Generic (b.left hs (old_in i)) (b.project hs (old_in i) '' G) ∧
              Generic s.next Gs ∧ Generic A Ga ∧ Generic P Gp ∧ Generic Q Gq ∧
              Z₁.get G = Z.get Gs ∧ R₁.get G = R.get Ga ∧ L₁.get G = L'.get Ga ∧
              (∀ a, a ∈ Z.get Gs ↔ ∃ r ∈ Gs, ∃ p f, r.val = pair p f ∧ pair ∅ a ∈ f) ∧
              TargetPartition t (Z.get Gs) ∧
              imageDomain t (Z.get Gs) ∈ extension full G ∧ part t t (Z.get Gs) ∈ extension full G ∧
              InducedPartial t (Z.get Gs) (R.get Ga) (L'.get Ga) ∧
              ReflexiveGraph t (R.get Ga) ∧ ReflexiveGraph t (L'.get Ga) ∧
              (∀ x ∈ t, ∀ y ∈ t, x ∈ y → (pair x y ∈ R.get Ga ↔
                ∃ p ∈ Ga, pair (pair x y) (pair p.val ∅) ∈ K)) ∧
              (∀ a ∈ prod t t, a ∈ L'.get Ga ↔ ∃ q ∈ Gq, split M q.val (fun _ g => a ∈ g)) ∧
              ∀ x z, pair x z ∈ part t t (Z.get Gs) →
                x ∈ z ∧ ∃ j ∈ t, Index M n t x j ∧ TraceAt (extension P Gp) t (H₀.get Gp) j z := by
  obtain ⟨T,E,J,X,Y,d,J',n,t,e,tbl,l,dn,reg,nt,te,_,hn,ht,Y',_,hy,_,_,_,bk,eb,all⟩ :=
    signed_prefix B down h hv scale hs sub hi out
  refine ⟨T,E,J,X,Y,d,J',n,t,e,tbl,l,dn,reg,nt,te,hn,ht,Y',hy,bk,eb,?_⟩
  intro K k H₀ H
  obtain ⟨_,hk,hh,_,ne,_,_,_,_,R,L',rr,ll,read⟩ := all K k H₀
  let P := d.bank.site hi
  let Q := firstOrder d.space hn ht hy
  let A := together d.space P Q
  let s := stageInput d.space P Q hn ht hk hh
  let b := joined d.bank hs sub hi out s.next
  obtain ⟨hm,sm,dense,Z,rz,un⟩ := s.marked_union B d.dom dn hi reg
  have W := d.space
  have tt := W.prod ht ht
  obtain ⟨Z₁,_,ze⟩ := site_name d.bank hs sub hi out s.next B (letters_mem W ht) hm sm rz
  obtain ⟨R',pr,er⟩ := s.prefix_name B tt s.guest rel_sub rr
  obtain ⟨L'',pl,el⟩ := s.prefix_name B tt s.host rel_sub ll
  obtain ⟨R₁,_,re⟩ := site_name d.bank hs sub hi out s.next B tt
    (pull_mem W tt s.next.carrier_mem s.guest) rel_sub pr
  obtain ⟨L₁,_,le⟩ := site_name d.bank hs sub hi out s.next B tt
    (pull_mem W tt s.next.carrier_mem s.host) rel_sub pl
  refine ⟨hk,hh,ne,hm,sm,dense,Z,R,L',Z₁,R₁,L₁,rz,rr,ll,?_⟩
  intro G g Gs Ga Gp Gq
  obtain ⟨gl,gs,ga,gp,gr,gh,_,guestRead,_,_⟩ := read G g
  obtain ⟨_,marks,partition,_,_,one,ind⟩ := un Gs gs
  have zval : Z.get Gs ∈ extension b.forcing G := by
    have v := Z₁.mem G
    rwa [ze G g] at v
  have tv : t ∈ extension b.forcing G := by
    have v := (Code.old B b.forcing ht).mem G
    rwa [Code.old_get B ht g] at v
  obtain ⟨dom,map⟩ := image_sets (generic_space B g) tv zval
  refine ⟨gl,gs,ga,gp,back_generic W P Q ga,ze G g,(re G g).trans (er Gs gs),
    (le G g).trans (el Gs gs),marks,partition,dom,map,ind R L' rr ll,gr,gh,guestRead,
    fun _ ha => back_host W P Q ga ll ha,?_⟩
  intro x z m
  obtain ⟨_,hx,hz⟩ := part_pair.mp m
  have img := (offsite_image B d hs sub hi out l hy hk H₀ G g).2.2
  exact (img x hx z hz).mp (one x z m)

end MixedBV.Ground.Relative.Native.Signed
end
