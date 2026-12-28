import IUPaths
import IUSimpleLaw
/-!
The book's right Følner convention (§10.7.5) and its equivalence to the
one-sided loss convention used by MedianTransport. We use the original
transport map, with Borelness now proved for the actual path relation.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}
open Weiss MeasureTheory
open scoped ENat
variable [MeasurableSpace X]
variable [StandardBorelSpace X]

open PathLabels
variable {Γ : Type*} [Group Γ]

/-- The definition in IU1075.Amenable, generalized in its universe. -/
def Amenable (Γ : Type*) [Group Γ] :=
  ∀ E : Finset Γ, ∀ ε : ℝ, 0 < ε → ∃ F : Finset Γ, F.Nonempty ∧
    ∀ g ∈ E, (F.card : ℝ) - (F.filter (fun a => a*g ∈ F)).card < ε * F.card

theorem loss_eq (F : Finset Γ) (g : Γ) :
    (F.card : ℝ) - (F.filter (fun a => a*g ∈ F)).card = loss F g := by
  rw [sub_eq_iff_eq_add,add_comm]
  exact_mod_cast (card_filter_add_card_filter_not (s:=F) (fun a => a*g ∈ F)).symm

theorem amenable_iff : Amenable Γ ↔ RightFolner Γ := by
  constructor
  · intro h E ε hp
    obtain ⟨F,hs,q⟩ := h E ε hp
    exact ⟨F,hs,fun g hg => (loss_eq F g).symm.trans_le (q g hg).le⟩
  · intro h E ε hp
    obtain ⟨F,hs,q⟩ := h E (ε/2) (by positivity)
    have p : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hs
    exact ⟨F,hs,fun g hg => (loss_eq F g).trans_lt
      ((q g hg).trans_lt (mul_lt_mul_of_pos_right (by linarith) p))⟩

namespace Coding
variable [Countable Γ] (A : Coding G Γ)

theorem first_m (g : Γ) : Measurable (fun x => A.paths.first x g) := by
  let f (x : X) (n : ℕ) := ∃ z, A.paths.P x z (A.paths.enum n * g)
  have ok (n : ℕ) : MeasurableSet {x | f x n} :=
    Quant.ex A.graph.quant measurable_id
      (P:=fun x z => A.paths.P x z (A.paths.enum n * g))
      (fun _ _ e => A.reach e) (A.path_m _)
  exact measurable_find (p:=f) (fun x => A.paths.available x g) ok

theorem Q_graph (g : Γ) : BorelRel (fun x z => A.paths.Q x g = z) := by
  refine (borel_ex (fun n : ℕ => Borel.and
    (borel_equal.pull ((A.first_m g).comp measurable_fst) (measurable_const (a:=n)))
    (A.path_m (A.paths.enum n * g)))).congr ?_
  rintro ⟨x,z⟩
  change (∃ n, A.paths.first x g = n ∧ A.paths.P x z (A.paths.enum n * g)) ↔ _
  constructor
  · rintro ⟨n,rfl,h⟩
    exact A.paths.unique (A.paths.Q_spec x g) h
  · intro h
    exact ⟨_,rfl,(show A.paths.Q x g = z from h) ▸ A.paths.Q_spec x g⟩

theorem Q_m (g : Γ) : Measurable (fun x => A.paths.Q x g) := by
  intro S hs
  have b : Borel (fun x => ∃ z, A.paths.Q x g = z ∧ z ∈ S) := by
    refine Quant.ex A.graph.quant measurable_id
      (P:=fun x z => A.paths.Q x g = z ∧ z ∈ S) ?_
      (Borel.and (A.Q_graph g) (hs.preimage measurable_snd))
    rintro x z ⟨rfl,_⟩
    exact A.reach (A.paths.Q_spec _ _)
  exact b.congr fun _ => by simp

theorem wt_m (F : Finset Γ) :
    Measurable (fun z : X × X => A.paths.wt F z.1 z.2) := by
  let f (g : Γ) (z : X × X) := if A.paths.Q z.1 g = z.2 then (1:ℝ) else 0
  have mf (g) : Measurable (f g) :=
    Measurable.ite (A.Q_graph g) measurable_const measurable_const
  have t := (F.measurable_sum (f:=f) (fun i _ => mf i)).div_const (F.card : ℝ)
  simpa [wt,f, ← sum_filter] using t

theorem bag_m (F : Finset Γ) :
    BorelRel (fun x z => z ∈ A.paths.support F x) := by
  refine (borel_ex (fun g => (borel_const (g ∈ F)).and (A.Q_graph g))).congr ?_
  intro z
  exact mem_image.symm

omit [StandardBorelSpace X] in
theorem val_eq (F : Finset Γ) (x : X) (U : Set X) :
    mass (A.paths.support F x) (A.paths.wt F x) U =
      ((A.paths.hits F x U).card : ℝ) / F.card := by
  rw [mass_filter,A.paths.wt_sum]
  have e : F.filter (fun g => A.paths.Q x g ∈ (A.paths.support F x).filter (· ∈ U)) =
      A.paths.hits F x U := by
    ext g
    simp only [hits,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_image_of_mem _ h.1,h.2⟩⟩
  rw [e]

variable {R : ℕ} {ε : ℝ} {F : Finset Γ}

omit [StandardBorelSpace X] in
theorem mass_le (good : Good F (words A.labels R) ε) {x y : X} (h : Near G R x y)
    (U : Set X) :
    mass (A.paths.support F y) (A.paths.wt F y) U ≤
      mass (A.paths.support F x) (A.paths.wt F x) U + ε := by
  obtain ⟨s,hs,p⟩ := A.word h
  have c : ((A.paths.hits F y U).card : ℝ) ≤
      (A.paths.hits F x U).card + (loss F s : ℝ) := by
    exact_mod_cast A.paths.hits_le F U p
  have f : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr good.1
  rw [A.val_eq,A.val_eq, div_le_iff₀ f, add_mul, div_mul_cancel₀ _ f.ne']
  exact c.trans (add_le_add le_rfl (good.2 s hs))

def rows (good : Good F (words A.labels R) ε) : SimpleRows G R ε where
  bag := A.paths.support F
  wt := A.paths.wt F
  mb := A.bag_m F
  mw := A.wt_m F
  reach := by
    intro x z hz
    obtain ⟨g,_,rfl⟩ := mem_image.mp hz
    exact A.reach (A.paths.Q_spec x g)
  pos := by intro x z _; unfold wt; positivity
  prob := A.paths.probability good.1
  near := by
    intro x y h U
    rw [abs_sub_le_iff]
    constructor <;> linarith [A.mass_le good h U,A.mass_le good (near_symm h) U]

include A in
theorem uamenable (a : Amenable Γ) : UAmenable G := by
  intro R ε hp
  obtain ⟨F,hF⟩ := amenable_iff.mp a (words A.labels R) (ε/2) (by positivity)
  have l := (A.rows hF).law
  rw [show 2*(ε/2) = ε by ring] at l
  exact ⟨_,l⟩

end Coding
end IUMedian
