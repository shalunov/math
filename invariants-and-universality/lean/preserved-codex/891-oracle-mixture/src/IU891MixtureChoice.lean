import IU891MixtureCylinder

/-! Only a sequence of reals is chosen. U and V will be the two
literal projection graphs on characteristic codes. The second
projection uniquely determines the exceptional set in each row. -/
open IU.SmallTests IU.SmallTests.DMeasure IU.SmallTests.Paste
open IU892Transfer
open IU891.Timed.RandomBank (Reads readsD name_exhaustion)
noncomputable section
namespace IU891.Timed.Mixture
universe u v
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5500
variable {X : Type u} [L.Structure X] {α : Type v}
variable {w c μ ν J W f g a b h k s r y z A B F G x i d E U V t : X}

def Named (J W μ c w f U V i r h : X) : Prop :=
  ∃ s y z, Get W i s ∧ Get U r y ∧ Get V r z ∧ WordCover J W μ c w f s y z h

theorem namedD (J W μ c w f U V i r h : α) :
    D (fun v : α → X => Named (v J) (v W) (v μ) (v c) (v w) (v f)
      (v U) (v V) (v i) (v r) (v h)) := by
  unfold Named
  apply D.ex; apply D.ex; apply D.ex
  apply D.conj; apply D.Get; apply D.conj; apply D.Get
  apply D.conj; apply D.Get; apply wordCoverD

theorem Named.unique (Z : ZF X) (hv : MapTo V c c)
    (p : Named J W μ c w f U V i r h) (q : Named J W μ c w f U V i r k) :
    h = k := by
  obtain ⟨_,_,z,_,_,g,hz,_⟩ := p
  obtain ⟨_,_,z',_,_,g',hk,_⟩ := q
  have eq := hv.single g' g
  subst z'
  exact hz.unique Z hk

theorem choose_rows (Z : ZF X) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hm : Probability μ c w) (hJ : ListsPairs J w) (hW : ListsWords W w)
    (hf : MapTo f c c) (hv : MapTo V c c)
    (pair : ∀ y z, y ∈ₘ c → z ∈ₘ c → ∃ r, r ∈ₘ c ∧ Get U r y ∧ Get V r z) :
    ∃ F, Graph F w ∧ ∀ i h, Get F i h → ∃ r, Named J W μ c w f U V i r h := by
  obtain ⟨p,hp⟩ := Z.product w c
  obtain ⟨Q,_,hq⟩ := Z.relation hp (fun e => ∃ h,
    Named (e (par J)) (e (par W)) (e (par μ)) (e (par c)) (e (par w)) (e (par f))
      (e (par U)) (e (par V)) (e fstV) (e sndV) h) (by apply D.ex; apply namedD)
  change ∀ i r, Get Q i r ↔ i ∈ₘ w ∧ r ∈ₘ c ∧ ∃ h, Named J W μ c w f U V i r h at hq
  obtain ⟨Y,hY,sel⟩ := choose_reals Z hw ad hc (A:=Q) (by
    intro i hi
    obtain ⟨s,g⟩ := hW.1.2.1 i hi
    obtain ⟨y,z,h,yc,zc,cov⟩ := word_cover Z hw ad hc hm hJ hW hf s
    obtain ⟨r,rc,gy,gz⟩ := pair y z yc zc
    exact ⟨r,rc,(hq i r).mpr ⟨hi,rc,h,s,y,z,g,gy,gz,cov⟩⟩)
  obtain ⟨pwr,pow⟩ := Z.power c
  obtain ⟨F,hF,read⟩ := Z.makeMap w pwr (fun e => ∃ r, Get (e (par Y)) (e fstV) r ∧
    Named (e (par J)) (e (par W)) (e (par μ)) (e (par c)) (e (par w)) (e (par f))
      (e (par U)) (e (par V)) (e fstV) r (e sndV))
    (by apply D.ex; apply D.conj; apply D.Get; apply namedD) (by
      intro i hi
      obtain ⟨r,g⟩ := hY.total hi
      obtain ⟨_,_,h,t⟩ := (hq i r).mp (sel i r g)
      have sub : Sub h c := by
        obtain ⟨_,_,_,_,_,_,_,nb,_⟩ := t
        exact nb.1.1
      refine ⟨h,⟨(pow h).mpr sub,r,g,t⟩,?_⟩
      rintro b ⟨_,v,gv,tb⟩
      have eq := hY.single gv g
      subst v
      exact Named.unique Z hv tb t)
  change ∀ i h, Get F i h → ∃ r, Get Y i r ∧ Named J W μ c w f U V i r h at read
  refine ⟨F,hF.1,fun i h g => ?_⟩
  obtain ⟨r,_,t⟩ := read i h g
  exact ⟨r,t⟩

end IU891.Timed.Mixture
