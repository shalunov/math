import IU1772SignedFilter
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

/-! Assemble the actual first successor computation for every raw
ground matrix of height events and every admissible graph matrix.
No statement here identifies an arbitrary height matrix with an
elementary station sequence. -/

def request (M t C K : ZFSet.{u}) := guest M t C (zeroMatrix t C K)

def raw (M C n t e : ZFSet.{u}) := prod C (Short M n (entries e t))

theorem raw_mem (W : Space M) (hc : C ∈ M) (hn : n ∈ M) (ht : t ∈ M) (he : e ∈ M) :
    raw M C n t e ∈ M := W.prod hc (short_mem W hn (W.prod he (letters_mem W ht)))

theorem first_empty (hy : Pow M (prod t t) Y)
    (hm : (∅ : ZFSet.{u}) ∈ M) (ho : OrdinalSet D) (dn : D ∈ n) :
    pair ∅ ∅ ∈ first M n t Y := by
  have none (x : ZFSet.{u}) : (∅ : ZFSet.{u}) ⊆ x := fun _ h => (notMem_empty _ h).elim
  exact (first_iff hy).mpr ⟨none _,hm,SmallIn.empty hm ho dn,hm,none _,
    fun _ h => (notMem_empty _ h).elim,fun _ h => (notMem_empty _ h).elim⟩

theorem empty_stage (ho : OrdinalSet e) (ht : t ∈ e) : (∅ : ZFSet.{u}) ∈ e := by
  obtain ⟨z,⟨hz,_,h⟩,_⟩ := ho.least (d := fun _ => True) ⟨_,ht,trivial⟩
  have e' := (eq_empty z).mpr fun a ha => h a ha trivial
  exact e' ▸ hz

variable (W : Space M) (B : GroundZF M) (P Q : InternalForcing M)

theorem stageInput (hn : n ∈ M) (ht : t ∈ M) (hk : K ∈ M) (hv : V ∈ M) :
    Inputs (together W P Q) n t ∅ (lifted W P Q n t V)
      (request M t (together W P Q).carrier K) (host M t (together W P Q).carrier) :=
  ⟨W,hn,ht,empty_mem W ht,lifted_mem W P Q hn ht hv,guest_mem W ht (together W P Q).carrier_mem
    (zero_mem W ht (together W P Q).carrier_mem hk),host_mem W ht (together W P Q).carrier_mem⟩

include B in
theorem stage_read (hn : n ∈ M) (ht : t ∈ M) (hk : K ∈ M) (hv : V ∈ M)
    (sub : V ⊆ prod (prod t t) P.carrier)
    (hd : D ∈ M) (ho : OrdinalSet D) (dn : D ∈ n) (hi : i ∈ D) :
    let A := together W P Q
    let U := lifted W P Q n t V
    let F := request M t A.carrier K
    let H := host M t A.carrier
    let d := stageInput W P Q hn ht hk hv
    ∃ Z : Code P, ∃ R L Y : Code A,
      ReadsTable P V Z ∧ ReadsTable A F R ∧ ReadsTable A H L ∧ ReadsTable A U Y ∧
      (∀ p f, pair p f ∈ d.next.carrier ↔ p ∈ A.carrier ∧
        f ∈ support M n t ∅ ∧ Legal A.carrier A.orderCode M U F H t ∅ p f) ∧
      (∀ G : Set d.next.Conditions, Generic d.next G → Generic A (d.prefixFilter G)) ∧
      ∀ G : Set A.Conditions, Generic A G →
        Generic P (front W P Q G) ∧ ReflexiveGraph t (R.get G) ∧
        (∀ x ∈ t, ∀ y ∈ t, x ∈ y →
          (pair x y ∈ R.get G ↔ ∃ p ∈ G, pair (pair x y) (pair p.val ∅) ∈ K)) ∧
        (∀ a ∈ prod t t, a ∈ L.get G ↔ ∃ p ∈ G, HostBit M a p.val) ∧
        (∀ a ∈ prod t t, (∃ p ∈ G, Force A p (memArgs A a R) (.mem 0 1)) ↔ a ∈ R.get G) ∧
        (∀ x ∈ t, ∀ z ∈ t, (∃ p ∈ G, One M A.carrier A.orderCode U t p.val (image x z)) ↔
          x ∈ z ∧ ∃ s ∈ t, Index M n t x s ∧ pair s z ∈ Z.get (front W P Q G)) ∧
        (∀ x ∈ t, ∀ y ∈ t, ∀ z ∈ t, ∀ w ∈ t,
          (∃ p ∈ G, Two M A.carrier A.orderCode F H t p.val (image x z) (image y w)) ↔
            (x = y ↔ z = w) ∧ (pair x y ∈ R.get G ↔ pair z w ∈ L.get G)) ∧
        (∀ x ∈ t, ∀ z ∈ t,
          (∃ p ∈ G, pair p.val {pair ∅ (image x z)} ∈ d.next.carrier) ↔
          x ∈ z ∧ (∃ s ∈ t, Index M n t x s ∧ pair s z ∈ Z.get (front W P Q G)) ∧
            pair z z ∈ L.get G) := by
  intro A U F H d
  obtain ⟨Z,Y,zz,yy,w⟩ := lifted_names W P Q B hn ht hv sub
  obtain ⟨R,L,rr,ll,h⟩ := graph_names A B ht (zero_mem W ht A.carrier_mem hk)
  refine ⟨Z,R,L,Y,zz,rr,ll,yy,fun _ _ => d.carrier,fun _ g => d.generic g,?_⟩
  intro G hG
  obtain ⟨rg,read,k⟩ := h hG
  refine ⟨front_generic W P Q hG,rg,?_,k,?_,?_,?_,?_⟩
  · intro x hx y hy l
    exact (read _ hx _ hy l).trans (exists_congr fun p => and_congr_right fun _ =>
      zero_iff (pair_mem_prod.mpr ⟨hx,hy⟩) p.property)
  · intro a ha
    exact (forcing_entry B hG rr (W.down (W.prod ht ht) ha)).trans (rr hG _).symm
  · intro x hx z hz
    rw [image_read W ht hx hz hG d.window yy,w hG _ hx _ hz]
    exact and_iff_right_of_imp And.left
  · exact fun _ hx _ hy _ hz _ hw => pair_read W ht hx hy hz hw hG d.guest d.host rr ll
  · intro x hx z hz
    rw [d.image_generic hd ho dn hi hx hz yy rr ll hG,w hG x hx z hz]
    have loop := rg.2.1 x hx
    simp only [loop,true_iff,and_assoc]
    exact and_iff_right_of_imp And.left

end MixedBV.Ground.Relative.Native.Signed
end
