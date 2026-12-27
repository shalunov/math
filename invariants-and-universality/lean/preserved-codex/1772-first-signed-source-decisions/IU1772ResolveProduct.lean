import IU1772ResolveReadout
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

theorem source_decisions (B : GroundZF M)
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
                  (pair x y ∉ R₁.get G ↔ pair z w ∉ L₁.get G)) := by
  obtain ⟨T,E,J,X,Y,d,J',n,t,e,tbl,l,dn,reg,nt,te,hn,ht,Y',hy,bk,eb,all⟩ :=
    source_boundary B down h hv scale hs sub hi out
  have cn := indexed_part d.space (base_index d.space h) d.ordinal l.1
  have ct := indexed_part d.space (base_index d.space h) d.ordinal l.2.1
  have rt := successor_regular d.space h cn reg dn hi ct nt
  obtain ⟨f,fm,pos⟩ := positions d.space h cn reg dn hi ct nt
  obtain ⟨idx,closed⟩ := prefix_closed d hi l hn ht hy h
  refine ⟨T,E,J,X,Y,d,J',n,t,e,tbl,l,dn,reg,nt,te,hn,ht,Y',hy,rt,top_closed d l h hi,
    site_closed d hi l h,closed,⟨f,fm,pos⟩,bk,eb,?_⟩
  intro K k N H
  obtain ⟨hk,hh,ne,sm,Z,R,L',W,Z₁,R₁,L₁,W₁,X₁,rz,rr,rl,rw,rx,read⟩ := all K k N
  have no (x) (hx : x ∈ t) := no_sign_failure d hi l hn ht hy h hk hx H
  obtain ⟨F₁,m⟩ := map_name _ B ht Z₁
  refine ⟨hk,hh,ne,sm,no,fun _ hx _ sg p leg => prefix_settle d hi l hn ht hy h hk hx sg p leg,
    Z,R,L',W,Z₁,R₁,L₁,W₁,X₁,F₁,rz,rr,rl,rw,rx,?_⟩
  intro G g Gs Ga Gp Gu Nu Np
  obtain ⟨gs,ga,gp,gq,ze,re,le,we,rd,lock,xe,pt,ind,_,alt,_⟩ := read G g
  obtain ⟨gu,sh,ru,rn,tu,hits,sp,rp,tp⟩ := above d hi l B h gp rd
  have miss (x) (hx : x ∈ t) (abs : x ∉ X₁.get G) :=
    ((alt x hx abs).resolve_left (fun b => no _ hx Ga b.2)).2
  refine ⟨gs,ga,gp,gq,ze,re,le,we,rd,lock,ground_hits d hi l h gp rd,
    gu,sh,ru,rn,tu,hits,sp,rp,tp,no_short B hn reg.1.1 idx closed ga,
    m G g,xe,pt,ind,miss,?_⟩
  intro a
  have eq : X₁.get G = t := by
    apply ZFSet.ext
    intro x
    refine ⟨fun k => (domain_iff.mp (xe ▸ k)).1,?_⟩
    intro hx
    by_contra out
    exact (miss x hx out).2 (rising d.space ht rt.1.1 hn reg.1.1 pos a hx)
  have dom : imageDomain t (Z₁.get G) = t := xe.symm.trans eq
  rw [m G g]
  have inj := ind.1
  rw [dom] at inj
  exact ⟨eq,inj,ind.2.2⟩

end Fusion
end MixedBV.Ground.Relative.Native.Signed
end
