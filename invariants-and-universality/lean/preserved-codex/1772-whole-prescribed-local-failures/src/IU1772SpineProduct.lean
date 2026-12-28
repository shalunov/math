import IU1772SpineTrim
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Spines
open IUActualGroundForcing ZFSet Thin
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


variable {S : ZFSet.{u}}

/- First signed site, using the continuous ordinal trace sequence on row zero.
   No inference of elementarity is made from a trace. -/
theorem first_embedding (B : GroundZF M)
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
        (∅ : ZFSet.{u}) ∈ books M rawSet t ∧
        ∃ R₀ N : Code P,
        ReadsTable P (trimmed M P.carrier n t ∅) R₀ ∧
        ReadsTable P (traceEvents P B ht R₀) N ∧
        ∀ K ∈ books M rawSet t,
          let H := heights P B ht N
          ∃ hk : K ∈ M, ∃ hh : H ∈ M,
          let s := stageInput d.space P Q hn ht hk hh
          let b := joined d.bank hs sub hi out s.next
          let full := b.forcing
          (∃ p, p ∈ full.carrier) ∧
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
              Generic U Gu ∧ Regular Nu t ∧ Regular Np t ∧ Regular Np n ∧
              OldClub Nu Np t ∧ HitsClubs M Np n t e (W₁.get G) ∧
              TraceRow M Np n t (R₀.get Gp) (N.get Gp) ∧
              (∀ z ∈ t, z ∈ R₀.get Gp ↔ pair ∅ z ∈ W₁.get G) ∧
              (∀ x ∈ t, RisingTraces M Np n t (N.get Gp) x) ∧
              F₁.get G = part t t (Z₁.get G) ∧
              X₁.get G = imageDomain t (Z₁.get G) ∧ TargetPartition t (Z₁.get G) ∧
              X₁.get G = t ∧ Injects t t (F₁.get G) ∧
              ∀ x y z w, pair x z ∈ F₁.get G → pair y w ∈ F₁.get G →
                (pair x y ∈ R₁.get G ↔ pair z w ∈ L₁.get G) ∧
                (pair x y ∉ R₁.get G ↔ pair z w ∉ L₁.get G) := by
  obtain ⟨T,E,J,X,Y,d,J',n,t,e,tbl,l,dn,reg,nt,te,hn,ht,Y',hy,
    rt,cu,cp,ca,⟨f,_,pos⟩,_,eb,all⟩ := source_decisions B down h hv scale hs sub hi out
  have zero := empty_stage te.2.1.1 te.1
  obtain ⟨R₀,N,r₀,nn,seq⟩ := named_traces d hi l B h ht zero
  refine ⟨T,E,J,X,Y,d,J',n,t,e,tbl,l,dn,reg,nt,te,hn,ht,Y',hy,rt,cu,cp,ca,
    eb,R₀,N,r₀,nn,?_⟩
  intro K k H
  obtain ⟨hk,hh,ne,_,_,_,Z,R,L',W,Z₁,R₁,L₁,W₁,X₁,F₁,rz,rr,rl,rw,rx,p⟩ := all _ k N
  refine ⟨hk,hh,ne,Z,R,L',W,Z₁,R₁,L₁,W₁,X₁,F₁,rz,rr,rl,rw,rx,?_⟩
  intro G g Gs Ga Gp Gu Nu Np
  obtain ⟨gs,ga,gp,gq,ze,re,le,we,rd,lock,_,gu,_,ru,_,_,_,_,rp,_,_,fe,xe,pt,_,_,total⟩ := p G g
  obtain ⟨rtp,c,hits,_⟩ := stationary d hi l gp B h rd
  obtain ⟨tr,v⟩ := seq Gp gp
  have good := tr.2.2.2.2.1
  exact ⟨gs,ga,gp,gq,ze,re,le,we,rd,lock,gu,ru,rtp,rp,c,hits,tr,
    fun _ z => (v _ z).trans (rd.2 _ zero _ z).symm,
    fun _ hx => rising d.space ht rt.1.1 hn reg.1.1 pos good hx,
    fe,xe,pt,total good⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Spines
end
