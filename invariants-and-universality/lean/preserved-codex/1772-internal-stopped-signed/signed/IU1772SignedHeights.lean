import IU1772SignedEvents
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

/-! A trace is a formula about an indexed family of sets in the
preparation extension. No elementarity of those sets is inferred. -/

def TraceAt (N t H j z : ZFSet.{u}) :=
  ∃ h ∈ N, pair j h ∈ H ∧ ∀ v ∈ t, v ∈ z ↔ v ∈ h

def traceFormula (W : Space M) :
    Test (vars M) (fun v => split M (v 0) (TraceAt M (v 1) (v 2))) :=
  splitTest W (arg M 0) (fun v => TraceAt M (v 1) (v 2))
    ((Test.edge W Slot.new.up.up Slot.new (arg M 2).up.up.up).and
      (Test.every W (arg M 1).up.up.up
        ((Test.mem Slot.new Slot.new.up.up).iff (Test.mem Slot.new Slot.new.up)))).ex

theorem trace_eq {N : ZFSet.{u}} (W : Space M) (X : Space N) :
    (traceFormula W).code = (traceFormula X).code := rfl

variable (P : InternalForcing M) (B : GroundZF M) (ht : t ∈ M) (H₀ : Code P)

theorem trace_truth {G : Set P.Conditions} (hG : Generic P G) (hj : j ∈ t) (hz : z ∈ t) :
    Holds (extension P G) (push (pair j z) (fun k => val P G ((Code.args (Code.old B P ht) H₀) k))) (traceFormula (ground_space P B)).code ↔
    TraceAt (extension P G) t (H₀.get G) j z := by
  let W := generic_space B hG
  have e := Code.old_get B ht hG
  have m : t ∈ extension P G := e ▸ (Code.old B P ht).mem G
  have l := W.down m hj
  have r := W.down m hz
  have hw := Code.args_names (Code.old B P ht) H₀
  have hv : Params (extension P G) (push (pair j z) (fun k => val P G ((Code.args (Code.old B P ht) H₀) k))) :=
    Params.cons (fun k => (mem_extension P G _).mpr ⟨_,(hw k).1,(hw k).2,rfl⟩) (W.pairing l r)
  refine ((traceFormula W).sound _ hv).trans ?_
  change split _ (pair j z) (TraceAt _ ((Code.old B P ht).get G) (H₀.get G)) ↔ _
  rw [e,split_iff,and_iff_right l,and_iff_right r]

def heights := events P (prod t t) (Code.args (Code.old B P ht) H₀) (traceFormula (ground_space P B)).code

theorem heights_read :
    heights P B ht H₀ ∈ M ∧ heights P B ht H₀ ⊆ prod (prod t t) P.carrier ∧
    ∀ G : Set P.Conditions, Generic P G → ∀ j ∈ t, ∀ z ∈ t,
      (∃ p ∈ G, pair (pair j z) p.val ∈ heights P B ht H₀) ↔
      TraceAt (extension P G) t (H₀.get G) j z := by
  have h := (ground_space P B).prod ht ht
  have w := Code.args_names (Code.old B P ht) H₀
  exact ⟨events_mem P B h w _,rel_sub,fun _ g _ hj _ hz =>
    (events_read P B h w (traceFormula (ground_space P B)).code g (pair_mem_prod.mpr ⟨hj,hz⟩)).trans (trace_truth P B ht H₀ g hj hz)⟩

theorem unique_height {N : ZFSet.{u}} (ho : OrdinalSet t) (hz : z ∈ t) (hx : x ∈ t)
    (fn : ∀ a b, pair j a ∈ H → pair j b ∈ H → a = b)
    (l : TraceAt N t H j z) (r : TraceAt N t H j x) : z = x := by
  obtain ⟨a,_,ha,h⟩ := l
  obtain ⟨b,_,hb,k⟩ := r
  rw [fn _ _ ha hb] at h
  apply ZFSet.ext
  intro y
  exact ⟨fun u => (k y (ho.1 _ hz _ u)).mpr ((h y (ho.1 _ hz _ u)).mp u),
    fun u => (h y (ho.1 _ hx _ u)).mpr ((k y (ho.1 _ hx _ u)).mp u)⟩

variable {S : ZFSet.{u}}

theorem offsite_image (d : Data M D L V T E J X Y) (hs : S ∈ M) (sub : S ⊆ D)
    (hi : i ∈ D) (out : i ∉ S) (l : Labels L V T E i n t e)
    (hy : Pow M (prod t t) U) (hk : K ∈ M) (A₀ : Code (d.bank.site hi)) :
    let hn := d.space.down d.bound l.1
    let ht := d.space.down d.bound l.2.1
    let P := d.bank.site hi
    let Q := firstOrder d.space hn ht hy
    let A := together d.space P Q
    let Z := heights P B ht A₀
    let s := stageInput d.space P Q hn ht hk (heights_read P B ht A₀).1
    let b := joined d.bank hs sub hi out s.next
    ∀ G : Set b.forcing.Conditions, Generic b.forcing G →
      let Ga := s.prefixFilter (decoded d.bank hs sub hi out s.next G)
      let Gp := front d.space P Q Ga
      Generic A Ga ∧ Generic P Gp ∧
      ∀ x ∈ t, ∀ z ∈ t, (∃ p ∈ Ga, One M A.carrier A.orderCode
        (lifted d.space P Q n t Z) t p.val (image x z)) ↔
        x ∈ z ∧ ∃ j ∈ t, Index M n t x j ∧
          TraceAt (extension P Gp) t (A₀.get Gp) j z := by
  intro hn ht P Q A Z s b G hG Ga Gp
  obtain ⟨_,r,_,k⟩ := by_formula P B d.space Q hn ht hk
    (Code.args_names (Code.old B P ht) A₀) (traceFormula (ground_space P B)).code
  have g := decoded_generic d.bank hs sub hi out s.next hG
  obtain ⟨ga,gp,h⟩ := k _ g
  refine ⟨ga,gp,?_⟩
  intro x hx z hz
  refine (h x hx z hz).trans ?_
  exact and_congr_right fun _ => exists_congr fun j => and_congr_right fun hj =>
    and_congr_right fun _ => trace_truth P B ht A₀ gp hj hz

end MixedBV.Ground.Relative.Native.Signed
end
