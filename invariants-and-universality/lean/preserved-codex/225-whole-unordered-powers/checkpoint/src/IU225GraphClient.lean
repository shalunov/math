import IU225PairClient
import IU222Unordered
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

open IU225.AEToFull

/-- Convert a many-valued graph to a map into sets of degrees by bounded
separation. In particular this gives a genuine coded table on arraySpace. -/
def fibre (M : Model.{u}) (R a : M.obj) :=
  pick M.empty fun s => ∀ t, M.mem t s ↔ M.mem t (IU222FO.degreeSpace M) ∧ Value M R a t

theorem fibreV (M : Model.{u}) (R : M.obj) : V (base M) (fibre M R) := by
  unfold fibre
  apply V.pick (V.const _)
  unfold Value; fd

def graphMap (M : Model.{u}) (R : M.obj) :=
  IU222FO.array M (arraySpace M) (fibre M R)

theorem graph_read (h : FiniteOutput A F) (p : Exact A a) (w : Rows A a) (d : M.obj) :
    M.mem d (read M (graphMap M F) a) ↔ Value M F a d := by
  rw [graphMap,IU222FO.array_read (IU222FO.array_spec (fibreV M F)) (bounded p w)]
  obtain ⟨s,k⟩ := sep (IU222FO.degreeSpace M) (p:=Value M F a) (by unfold Value; fd)
  unfold fibre
  rw [pick_spec (p:=fun s => ∀ t, M.mem t s ↔ M.mem t (IU222FO.degreeSpace M) ∧ Value M F a t)
    k (fun z hz => M.ext z s fun t => (hz t).trans (k t).symm),k]
  apply and_iff_right_of_imp
  obtain ⟨_,_,u,v⟩ := h _ p w
  intro hd
  obtain ⟨i,hi,rfl⟩ := (v d).mp hd
  obtain ⟨r,e⟩ := u _ hi
  rw [e]; exact IU222FO.degree_bound r

theorem native_exact_iff (A : ListCode M) (a : M.obj) :
    IU222FO.ArrayOf M (nativeSites A) (read M a) a ↔ Exact A a := by
  have e (z : M.obj) : (∃ i, M.mem i (nativeSites A) ∧ z = M.ordered i (read M a i)) ↔
      ∃ i, A.Pos i ∧ z = M.ordered i.v (get a i) := by
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨ok,ht⟩ := (native_sites_spec A i).mp hi
      let j : N M := ⟨i,ok⟩
      have eq : asN M i = j := asN_v j
      exact ⟨j,eq ▸ ht,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨_,native_site_mem A i hi,rfl⟩
  exact ⟨fun v z => (v z).trans (e z),fun v z => (v z).trans (e z).symm⟩

theorem graph_finite (h : FiniteOutput A F) :
    IU222FO.FiniteOutput M (nativeSites A) (graphMap M F) := by
  intro b hb
  have w : Rows A b := fun i hi =>
    (hb.2 i.v (native_site_mem A i hi)).imp fun _ e => e.symm
  have p := (native_exact_iff A b).mp hb.1
  obtain ⟨n,g,u,v⟩ := h _ p w
  have eq (d) := (graph_read h p w d).trans (v d)
  refine ⟨⟨n,g,fun d => (eq d).trans ?_⟩,?_⟩
  · exact ⟨fun ⟨i,hi,e⟩ => ⟨i,hi,e.symm⟩,fun ⟨i,hi,e⟩ => ⟨i,hi,e.symm⟩⟩
  intro d hd
  obtain ⟨i,hi,rfl⟩ := (eq d).mp hd
  exact (u i hi).imp fun _ e => e.symm

/-- Restricting to the native numbering changes neither the draw nor
its domain. This is equality of internal graphs. -/
def stripeDraw (A : ListCode M) (r : Real M) :=
  IU221FO.sample (nativeSites A) (nativeNumbering A) r

theorem stripeX (A : ListCode M) (r : Real M) (i : N M) (hi : A.Pos i) :
    IU222FO.X M (nativeBases A) (stripeDraw A r) i.v =
      join (A.baseAt (lo i)) (row r i) := by
  rw [IU222FO.X,native_base_read A i hi,stripeDraw,
    sampled_native_row (native_site_mem A i hi) (native_serial A i hi)]

theorem sameDraw {r : Real M} (v : Draw A r a) :
    IU222FO.draw M (nativeSites A) (nativeBases A) (stripeDraw A r) = a := by
  apply IU222FO.array_eq (IU222FO.drawn _ _ _ _) ((native_exact_iff A a).mpr v.1)
  intro z hz
  obtain ⟨ok,p⟩ := (native_sites_spec A z).mp hz
  let i : N M := ⟨z,ok⟩
  have eq : asN M z = i := asN_v i
  have hi : A.Pos i := eq ▸ p
  exact (congrArg degree (stripeX A r i hi)).trans (v.2 i hi).symm

end IU225.Necessity
