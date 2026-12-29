import PFJ.Tapes
import PFJ.Geometry
import PFJ.Pack
import PFJ.Extract

noncomputable section
open MeasureTheory Set Filter Function
open scoped Classical Topology
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open IUA41 PFJ.Cyclic PFJ.Geo

namespace PFJ.Tree

variable {k m : ℕ} {I : Type} [Fintype I]

def stream (k : ℕ) (β : Cantor) : Cantor := fun e => β (bit k e)
abbrev Labels (k : ℕ) (β : Cantor) := Pack.Sample k (stream k β)
abbrev prob (k : ℕ) (β : Cantor) := Pack.law k (stream k β)
def raw {β : Cantor} (w : Labels k β) : Grid k := fun e => (w e).val

def visible (v : Grid k) (z : Cantor) : Grid k :=
  fun e i => if sees z e i then v e i else 0

def branch (v : Grid k) (z : Cantor) := pair z (wrap (visible v z))

@[simp] theorem read_branch (v : Grid k) (z : Cantor) : even (branch v z) = z :=
  even_pair _ _

theorem branch_inj (v : Grid k) : Injective (branch v) :=
  fun x y h => by simpa only [read_branch] using congrArg even h

theorem branch_address (v : Grid k) (z : Cantor) : actualDegree z ≼ actualDegree (branch v z) :=
  (below_real _ _).mpr (pairL _ _)

@[fun_prop] theorem stream_cont : Continuous (stream k) :=
  continuous_pi fun _ => continuous_apply _

@[fun_prop] theorem branch_cont : Continuous (uncurry (branch (k := k))) := by
  have hv : Continuous (fun p : Grid k × Cantor => visible p.1 p.2) := by
    refine continuous_pi fun e => continuous_pi fun i => ?_
    exact (continuous_of_discreteTopology
      (f := fun q : Bool × G => if q.1 then q.2 else 0)).comp
        (((sees_continuous e i).comp continuous_snd).prodMk
          ((continuous_apply i).comp ((continuous_apply e).comp continuous_fst)))
  exact cont_pair continuous_snd (wrap_cont.comp hv)

theorem branch_fixed (v : Grid k) : Continuous (branch v) :=
  (branch_cont (k := k)).comp (f := fun z : Cantor => (v,z)) (continuous_const.prodMk continuous_id)

theorem raw_measurable {β : Cantor} : Measurable (raw (k := k) (β := β)) :=
  measurable_pi_iff.mpr fun e => measurable_subtype_coe.comp (measurable_pi_apply e)

theorem joint_measurable {β : Cantor} :
    Measurable (uncurry (fun w : Labels k β => branch (raw w))) :=
  (branch_cont (k := k)).measurable.comp (f := fun p : Labels k β × Cantor => (raw p.1,p.2))
    (((raw_measurable (k := k) (β := β)).comp measurable_fst).prodMk measurable_snd)

omit [Fintype I] in
@[simp] theorem addresses_branch (v : Grid k) (z : I → Cantor) :
    addresses (branch v ∘ z) = z := funext fun _ => read_branch _ _

theorem merge_branch (v : Grid k) (z : I → Cantor) :
    merge k (branch v ∘ z) = fun e i => if mask z e i then v e i else 0 := by
  funext e i
  simp only [merge,comp_apply,branch,odd_pair,unwrap_wrap,visible]
  by_cases h : mask z e i = true
  · rw [ite_eq_left h]
    obtain ⟨j,hj⟩ := (mask_iff _ _ _).mp h
    apply le_antisymm
    · apply Finset.sup_le
      intro l _
      split
      · exact le_rfl
      · exact Fin.zero_le _
    · exact le_trans (by simp only [hj,ite_true,le_refl])
        (Finset.le_sup (f := fun l => if sees (z l) e i then v e i else 0) (Finset.mem_univ j))
  · rw [ite_eq_right h]
    apply le_antisymm
    · apply Finset.sup_le
      intro j _
      rw [ite_eq_right (show ¬ sees (z j) e i = true from fun hj => h ((mask_iff _ _ _).mpr ⟨j,hj⟩))]
    · exact Fin.zero_le _

theorem merge_obs {β : Cantor} (w : Labels k β) (z : I → Cantor) :
    merge k (branch (raw w) ∘ z) = Pack.observe (mask z) w := merge_branch _ _

theorem restrict_branch (v : Grid k) (z : I → Cantor) (j : I) :
    branch (merge k (branch v ∘ z)) (z j) = branch v (z j) := by
  rw [merge_branch]
  unfold branch
  congr 2
  funext e i
  unfold visible
  by_cases h : sees (z j) e i = true
  · simp only [h,ite_true,(mask_iff z e i).mpr ⟨j,h⟩]
  · simp [h]

abbrev sel (S : Finset (Fin m)) (x : Fin m → Cantor) : S → Cantor := fun j => x j.val

theorem selected_le {S : Finset (Fin m)} {x : Fin m → Cantor} (a : Degree) (i : S) :
    actualDegree (sel S x i) ≼ face a (S.image x) :=
  point_le_face _ (Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩)

theorem selected_below {S : Finset (Fin m)} {x : Fin m → Cantor} {a d : Degree}
    (h : a ≼ d) (hx : ∀ i : S, actualDegree (sel S x i) ≼ d) :
    face a (S.image x) ≼ d := by
  apply face_below.mpr
  refine ⟨h,?_⟩
  intro y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
  exact hx ⟨i,hi⟩

end PFJ.Tree
