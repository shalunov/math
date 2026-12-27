import StageFunction1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative

/- Cantor topology on the actual subsets of omega represented in Y.
The two inputs carry the product topology. -/
open scoped Classical
variable {Y W n m a c D : ZFSet.{u}}

def char (Y : ZFSet.{u}) (x : ↥Y) (i : ℕ) : Bool := if number i ∈ x.val then true else false

abbrev realTop (Y : ZFSet.{u}) : TopologicalSpace ↥Y :=
  TopologicalSpace.induced (char Y) inferInstance

theorem numbered (h : n ∈ omega) : ∃ i, n = number i := by
  induction n using Quotient.inductionOn with
  | _ x =>
    obtain ⟨⟨n⟩,e⟩ := h
    exact ⟨n,ZFSet.sound e⟩

theorem real_faithful (hy : Pow M omega Y) : Function.Injective (char Y) := by
  intro x y e
  have sub (t : ↥Y) : t.val ⊆ omega := ((hy.2 _).mp t.property).2
  apply Subtype.ext
  apply ZFSet.ext
  intro n
  by_cases h : n ∈ omega
  · obtain ⟨i,rfl⟩ := numbered h
    have k := congrFun e i
    simpa [char] using k
  exact iff_of_false (fun m => h (sub x m)) (fun m => h (sub y m))

section
variable (Y : ZFSet.{u})
local instance : TopologicalSpace ↥Y := realTop Y

theorem coord_open {n} (hn : n ∈ omega) (p : Prop) :
    IsOpen {x : ↥Y | n ∈ x.val ↔ p} := by
  obtain ⟨i,rfl⟩ := numbered hn
  have k : Continuous (char Y) := continuous_induced_dom
  have t : Continuous (fun x => char Y x i) := (continuous_apply i).comp k
  have l := (isOpen_discrete {b : Bool | b = true ↔ p}).preimage t
  simpa only [Set.preimage_ofPred_eq,char,ite_eq_left_iff,Bool.false_eq_true,imp_false,
    not_not] using l

theorem literal_open (a : ZFSet.{u}) :
    IsOpen {p : ↥Y × ↥Y | Lit omega digits ∅ one p.1.val p.2.val a} := by
  simp only [Lit,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_or]
  apply isOpen_iUnion
  intro j
  by_cases hj : j ∈ omega
  · simp only [hj,Set.ofPred_true,Set.univ_inter]
    apply isOpen_iUnion
    intro b
    have k (p : Prop) : IsOpen { _x : ↥Y × ↥Y | p } := by
      by_cases e : p <;> simp [e]
    exact (k _).inter (((k _).inter ((coord_open Y hj _).preimage continuous_fst)).union
      ((k _).inter ((coord_open Y hj _).preimage continuous_snd)))
  simp [hj]

theorem cylinder_open (hc : c ∈ cyls M) :
    IsOpen {p : ↥Y × ↥Y | Hit omega digits ∅ one c p.1.val p.2.val} := by
  have k := finite_domain (fin_mem.mp hc).2.2
  simp only [Hit,Set.ofPred_forall]
  exact k.isOpen_biInter (fun a _ => literal_open Y a)
end



def OneSet (D Y n : ZFSet.{u}) :=
  {p : ↥Y × ↥Y | ∃ t, pair (pair p.1.val p.2.val) t ∈ D ∧ n ∈ t}

def AllFSigma (D Y : ZFSet.{u}) :=
  letI : TopologicalSpace ↥Y := realTop Y
  ∀ n ∈ omega, ∃ F : ℕ → Set (↥Y × ↥Y), (∀ j, IsClosed (F j)) ∧ OneSet D Y n = ⋃ j, F j

theorem tests_fsigma {N : ZFSet.{u}} (k : StageFunction N W Y D)
    (sub : W ⊆ Events M) : AllFSigma D Y := by
  let _ : TopologicalSpace ↥Y := realTop Y
  intro n hn
  let F := fun j : ℕ => {p : ↥Y × ↥Y |
    ClosedPiece N omega digits ∅ one W n (number j) p.1.val p.2.val}
  refine ⟨F,?_,?_⟩
  · intro j
    let A := {p : ↥Y × ↥Y | ∃ c ∈ N, tuple n (number j) c ∈ W ∧
      Hit omega digits ∅ one c p.1.val p.2.val}
    change IsClosed Aᶜ
    apply IsOpen.isClosed_compl
    simp only [A,Set.ofPred_exists,Set.ofPred_and]
    apply isOpen_iUnion
    intro c
    by_cases hc : c ∈ N
    · by_cases t : tuple n (number j) c ∈ W
      · simp only [hc,t,Set.ofPred_true,Set.univ_inter]
        exact cylinder_open Y (M := M) (pair_mem_prod.mp (pair_mem_prod.mp (sub t)).2).2
      simp [t]
    simp [hc]
  ext p
  change (∃ t, pair (pair p.1.val p.2.val) t ∈ D ∧ n ∈ t) ↔ _
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨t,h,ht⟩
    obtain ⟨m,hm,q⟩ := (k.2.2.2 _ p.1.property _ p.2.property t h n hn).mp ht
    obtain ⟨j,rfl⟩ := numbered hm
    exact ⟨j,q⟩
  rintro ⟨j,hj⟩
  obtain ⟨t,h,_⟩ := k.2.2.1.2 _ (pair_mem_prod.mpr ⟨p.1.property,p.2.property⟩)
  exact ⟨t,h,(k.2.2.2 _ p.1.property _ p.2.property t h n hn).mpr ⟨_,number_mem j,hj⟩⟩

theorem weights_fsigma {R : InternalForcing M} {G : Set R.Conditions}
    (B : GroundZF M) (hw : omega ∈ M) (hb : digits.{u} ∈ M)
    (w : Weights R W) (g : Generic R G) :
    ∃ Y D, StageFunction (extension R G) (val R G W) Y D ∧ AllFSigma D Y := by
  have st := stock_in_extension R g B.basic
  obtain ⟨Y,D,k⟩ := form_function (generic_space B g) (st hw) (st hb) (reads_mem R w)
  exact ⟨Y,D,k,tests_fsigma (M := M) k (fun z hz => ((w.2.2 g z).mp hz).1)⟩


end IU1634.Internal
