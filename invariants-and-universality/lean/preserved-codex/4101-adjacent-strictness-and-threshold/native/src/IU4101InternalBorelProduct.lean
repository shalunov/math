import IU4101InternalLabeledTruth
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101CodedForce
open IU4102 IU4103 IU4103.Form IU4101InternalCollapse
universe u
variable {V : Type u} [Membership V V]

theorem matrix_pull_first (H : ZF V) (w P Q W X : V) :
    ∃ Y : V, ∀ n z : V, val Y n z ↔ n ∈ w ∧ z ∈ W ∧
      ∃ p q : V, p ∈ P ∧ q ∈ Q ∧ pair z p q ∧ val X n p := by
  apply truth_relation H w W (fun n z => ∃ p q : V,
    p ∈ P ∧ q ∈ Q ∧ pair z p q ∧ val X n p)
    (ex (ex (both (.mem 1 7) (both (.mem 0 8) (both (pairF 2 1 0) (valF 9 3 1))))))
    (push P (push Q fun _ => X))
  intros
  simp only [exS,andS,sat,pairS,valS,push]

theorem pull_evaluation_first (H : ZF V) {w E P Q A T X W G T' : V}
    (typ : IU4101.Matrix w E)
    (prod : ∀ z, z ∈ W ↔ ProductRow P Q z)
    (orderP : ∀ p q, Below A p q ↔ p ∈ P ∧ q ∈ P ∧ sub q p)
    (orderW : ∀ z t, Below G z t ↔ ProductBelow P Q z t)
    (atoms : ∀ n p q z : V, n ∈ w → p ∈ P → q ∈ Q → pair z p q →
      (val T' n z ↔ val T n p))
    (evalP : ∀ n : V, n ∈ w → ∀ p : V, val X n p ↔ NorTruth P A E T X n p) :
    ∃ Y : V, (∀ n : V, n ∈ w → ∀ z : V, val Y n z ↔ NorTruth W G E T' Y n z) ∧
      (∀ n p q z : V, n ∈ w → p ∈ P → q ∈ Q → pair z p q →
        (val Y n z ↔ val X n p)) := by
  obtain ⟨Y,hy⟩ := matrix_pull_first H w P Q W X
  have read (n p q z : V) (nw : n ∈ w) (hp : p ∈ P) (hq : q ∈ Q) (hz : pair z p q) :
      val Y n z ↔ val X n p := by
    constructor
    · intro h
      obtain ⟨_,_,p',q',_,_,hz',v⟩ := (hy n z).mp h
      exact (pairInj hz hz').1.symm ▸ v
    · exact fun h => (hy n z).mpr ⟨nw,(prod z).mpr ⟨p,q,hp,hq,hz⟩,p,q,hp,hq,hz,h⟩
  have trig (n p q z : V) (nw : n ∈ w) (hp : p ∈ P) (hq : q ∈ Q) (hz : pair z p q) :
      Trigger E T' Y n z ↔ Trigger E T X n p :=
    or_congr (atoms n p q z nw hp hq hz) (exists_congr fun j =>
      and_congr_right fun e => read j p q z (IU4101.matrixType typ e).2 hp hq hz)
  refine ⟨Y,?_,read⟩
  intro n nw z
  constructor
  · intro yz
    obtain ⟨_,zw,p,q,hp,hq,hz,px⟩ := (hy n z).mp yz
    have pn := (evalP n nw p).mp px
    refine ⟨zw,fun t _ tz => ?_⟩
    obtain ⟨r,s,p',q',hr,hs,_,_,tr,zp,rp,_⟩ := (orderW t z).mp tz
    obtain ⟨rfl,rfl⟩ := pairInj hz zp
    intro ht
    exact pn.2 r hr ((orderP r p).mpr ⟨hr,hp,rp⟩) ((trig n r s t nw hr hs tr).mp ht)
  · intro nf
    obtain ⟨p,q,hp,hq,hz⟩ := (prod z).mp nf.1
    refine (read n p q z nw hp hq hz).mpr ((evalP n nw p).mpr ⟨hp,?_⟩)
    intro r hr rp ht
    obtain ⟨t,tr⟩ := pairExists H r q
    exact nf.2 t ((prod t).mpr ⟨r,q,hr,hq,tr⟩)
      ((orderW t z).mpr ⟨r,q,p,q,hr,hq,hp,hq,tr,hz,((orderP r p).mp rp).2.2,fun _ h => h⟩)
      ((trig n r q t nw hr hq tr).mpr ht)

end IU4101CodedForce
