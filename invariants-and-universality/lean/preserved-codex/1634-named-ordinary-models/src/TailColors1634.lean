import NumberRows1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P R : InternalForcing M} {G : Set R.Conditions}
  {V r X Z I : ZFSet.{u}} {holds : ZFSet.{u} → Prop}

def Accepted (X r : ZFSet.{u}) (holds : ZFSet.{u} → Prop) (v : ZFSet.{u}) :=
  ∃ d ∈ X, pair v d ∈ r ∧ holds d

include B in
theorem tail_colors (w : TailLaw P R G X holds) (v : Square M V) (k : Roster M V X r)
    (im : I ∈ M) (z : Ranked M Z) (u : CompatibleRow R I Z) :
    ∃ L ∈ M, IsFunc Z V L ∧ ∀ i ∈ I, ∀ y : R.Conditions,
      pair i y.val ∈ Z → ∀ a, pair (pair i y.val) a ∈ L →
        ((ActiveLine P (restrictFilter P G) Z i (pair i y.val) ∧ Accepted X r holds a) ↔ y ∈ G) := by
  have rm := k.mem
  let T := relation Z V (fun z a => ∃ i ∈ M, ∃ x ∈ M, z = pair i x ∧
    ∃ p ∈ M, ∃ d ∈ M, x = pair p d ∧ pair a d ∈ r)
  have tm : T ∈ M := B.rel z.1 v.mem (by internal_def)
  obtain ⟨L,lm,f,s⟩ := Ranked.pick B (v.rank v.mem (B.idBound v.mem)) z.1 tm (by
    intro y t
    obtain ⟨i,j,x,b,rfl⟩ := mem_prod.mp (u.1 t)
    have m := R.down R.carrier_mem b
    obtain ⟨q,d,dm,eq⟩ := w.above.split ⟨_,b⟩
    have e : x = pair q.val d := eq
    have h := w.sub b
    rw [e] at h
    obtain ⟨a,l,g⟩ := k.total _ (pair_mem_prod.mp h).2
    exact ⟨_,l,rel_mem.mpr ⟨t,l,_,B.transitive im j,_,m,rfl,
      _,P.down P.carrier_mem q.property,_,dm,e,g⟩⟩)
  refine ⟨_,lm,f,?_⟩
  intro i j y b a e
  obtain ⟨p,d,dm,eq⟩ := w.above.split y
  obtain ⟨_,_,_,_,_,_,e',_,_,_,_,a',q⟩ := rel_mem.mp (s e)
  have key := (pair_inj.mp (eq.symm.trans ((pair_inj.mp e').2.trans a'))).2
  have ad : pair a d ∈ r := key.symm ▸ q
  rw [w.hit y p d eq]
  constructor
  · rintro ⟨⟨_,_,t,j,h⟩,x,_,e,k'⟩
    have l : P.le t p := active_entry h eq
    obtain ⟨r,m,y,z,o,g,le⟩ := j
    exact ⟨⟨r,m,y,z,o,g,P.trans (p := y) (q := t) (r := p) le l⟩,k.unique _ _ _ e ad ▸ k'⟩
  rintro ⟨m,t⟩
  have ym := R.down R.carrier_mem y.property
  exact ⟨⟨b,⟨_,ym,rfl⟩,p,m,_,B.transitive im j,_,ym,rfl,_,P.down P.carrier_mem p.property,
    _,dm,eq,P.refl _⟩,_,(pair_mem_prod.mp (k.sub ad)).2,ad,t⟩

end IU1634.Internal
