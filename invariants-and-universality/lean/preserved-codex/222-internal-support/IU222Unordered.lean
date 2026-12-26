import IU222Family
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

variable {I K a H B F r t : M.obj}

/-- L is the family of supports, B the indexed family of maps and Z the
    graph of the fixed positive sizes. All three are objects of M. -/
def Fixed (M : Model.{u}) (I L B Z : M.obj) :=
  FiniteIn M L ∧ ∀ F, M.mem F L →
    Head M I F ∧ FiniteOutput M F (read M B F) ∧
    M.mem (read M Z F) M.omega ∧ 0 < asN M (read M Z F)

def Piece (M : Model.{u}) (a B r F : M.obj) := Output M F a (read M B F) r

def Partition (M : Model.{u}) (I a H L B Z r : M.obj) :=
  (∀ d, M.mem d (Output M I a H r) ↔ ∃ F, M.mem F L ∧ M.mem d (Piece M a B r F)) ∧
  (∀ F G, M.mem F L → M.mem G L → F ≠ G →
    ∀ d, M.mem d (Piece M a B r F) → ¬ M.mem d (Piece M a B r G)) ∧
  ∀ F, M.mem F L →
    Size M (Piece M a B r F) (asN M (read M Z F)) ∧
    ∀ d, M.mem d (Piece M a B r F) ↔ M.mem d (Output M I a H r) ∧ Exact M I F a r d

def FamilyInput (M : Model.{u}) (I K H : M.obj) :=
  ∀ k, M.mem k K → FiniteOutput M I (read M H k)

def Decomposition (M : Model.{u}) (I K a H : M.obj) :=
  ∃ L B Z,
    (∀ k, M.mem k K → Fixed M I (read M L k) (read M B k) (read M Z k)) ∧
    Typical M I (fun r => ∀ k, M.mem k K →
      Partition M I a (read M H k) (read M L k) (read M B k) (read M Z k) r)

theorem fixed (h : FiniteOutput M I H) (u : Regular M I a H t) :
    Fixed M I (family M I a H t) (maps M I a H) (sizes M I a H t) := by
  refine ⟨family_fin h _ _,fun F hF => ?_⟩
  have f := family_head h u.1 hF
  rw [maps_spec f,sizes_spec f,asN_v]
  exact ⟨f,map_total _ _ _ _ _,N.ok _,(family_pos h u.1 f).mp hF⟩

theorem piece_eq (f : Head M I F) (a H r : M.obj) :
    Piece M a (maps M I a H) r F = value M I a H F r := by
  rw [Piece,Output,maps_spec f,map_apply (draw_degrees _ _ _ _)]
  rfl

theorem partition (h : FiniteOutput M I H) (u : Regular M I a H t) (v : Regular M I a H r) :
    Partition M I a H (family M I a H t) (maps M I a H) (sizes M I a H t) r := by
  have e (F) (hF : M.mem F (family M I a H t)) (d) :
      M.mem d (Piece M a (maps M I a H) r F) ↔ M.mem d (Output M I a H r) ∧ Exact M I F a r d := by
    have f := family_head h u.1 hF
    rw [piece_eq f,read_block h v.1 f]
  refine ⟨fun d => ⟨fun hd => ?_,?_⟩,?_,?_⟩
  · have z : M.mem (support M I a r d) (family M I a H t) := by
      rw [family_eq h u v,family_spec]
      exact ⟨_,hd,rfl⟩
    exact ⟨_,z,(e _ z d).mpr ⟨hd,support_spec _ _ _ _ _⟩⟩
  · rintro ⟨_,f,p⟩
    exact ((e _ f d).mp p).1
  · intro F G f g ne d x y
    exact ne (exact_unique ((e F f d).mp x).2 ((e G g d).mp y).2)
  · intro F hF
    have f := family_head h u.1 hF
    refine ⟨?_,e F hF⟩
    rw [piece_eq f,sizes_spec f,asN_v,stable_eq (u.2 F f) (v.2 F f)]
    exact card_spec (block_total _ _ _ _ _ _).1

theorem simultaneous_regular (m : FairFacts M) (s : FiniteSlices M) (l : CaptureFor M I)
    (c : CountableIn M I) (k : CountableIn M K) (h : FamilyInput M I K H) (a : M.obj) :
    Typical M I (fun r => ∀ j, M.mem j K → Regular M I a (read M H j) r) :=
  m.simultaneous c k (fun j r => Regular M I a (read M H j) r)
    (by apply d_regular <;> fo) (fun _ hj => regular m s l c (h _ hj) a)

/-- Conditional on the independent analytic and real-list statements,
    including the precise one-row finite-slice inlet. No AD instantiation. -/
theorem unordered_of_inputs (m : FairFacts M) (s : FiniteSlices M) (l : CaptureFor M I)
    (c : CountableIn M I) (k : CountableIn M K) (a : M.obj) (h : FamilyInput M I K H) :
    Decomposition M I K a H := by
  have good := simultaneous_regular m s l c k h a
  obtain ⟨t,_,ht⟩ := realize m c good
  have dl : V (base M) (fun j => family M I a (read M H j) t) := by apply d_family <;> fo
  have db : V (base M) (fun j => maps M I a (read M H j)) := by apply d_maps <;> fo
  have dz : V (base M) (fun j => sizes M I a (read M H j) t) := by apply d_sizes <;> fo
  refine ⟨array M K (fun j => family M I a (read M H j) t),
    array M K (fun j => maps M I a (read M H j)),
    array M K (fun j => sizes M I a (read M H j) t),?_,?_⟩
  · intro j hj
    rw [array_read (array_spec dl) hj,array_read (array_spec db) hj,array_read (array_spec dz) hj]
    exact fixed (h j hj) (ht j hj)
  · apply good.imp
    intro r _ u j hj
    rw [array_read (array_spec dl) hj,array_read (array_spec db) hj,array_read (array_spec dz) hj]
    exact partition (h j hj) (ht j hj) (u j hj)

theorem d_output {i h : Γ → M.obj} (u : V A i) (v : V A h) :
    D A (fun t => FiniteOutput M (i t) (h t)) := by
  unfold FiniteOutput DegreesAt ArrayOf; fb222

theorem d_fixed {i a h r : Γ → M.obj} (u : V A i) (v : V A a) (w : V A h) (p : V A r) :
    D A (fun t => Fixed M (i t) (a t) (h t) (r t)) := by
  unfold Fixed
  repeat' first | with_reducible apply d_output | fb1

theorem d_partition {i a h j b z r : Γ → M.obj} (u : V A i) (v : V A a) (w : V A h)
    (q : V A j) (g : V A b) (o : V A z) (p : V A r) :
    D A (fun t => Partition M (i t) (a t) (h t) (j t) (b t) (z t) (r t)) := by
  unfold Partition Piece Output Exact X row
  repeat' first | with_reducible apply d_size | fb1

theorem d_decomposition {i k a h : Γ → M.obj} (u : V A i) (v : V A k) (w : V A a) (p : V A h) :
    D A (fun t => Decomposition M (i t) (k t) (a t) (h t)) := by
  unfold Decomposition
  repeat' first | with_reducible apply d_fixed | with_reducible apply d_partition | fb1

def Unordered (M : Model.{u}) :=
  ∀ I K a H, CountableIn M I → CountableIn M K → Rows M I a →
    FamilyInput M I K H → Decomposition M I K a H

theorem unordered_conditional (M : Model.{u}) (m : FairFacts M)
    (s : FiniteSlices M) (l : ∀ J, CountableIn M J → CaptureFor M J) : Unordered M :=
  fun _ _ a _ c k _ h => unordered_of_inputs m s (l _ c) c k a h

theorem unordered_finite (m : FairFacts M) (s : FiniteSlices M) (f : FiniteIn M I)
    (k : CountableIn M K) (a : M.obj) (h : FamilyInput M I K H) : Decomposition M I K a H :=
  unordered_of_inputs m s (capture_finite f) (finite_countable f) k a h

theorem unordered_formula (M : Model.{u}) :
    ∃ (φ : Formula) (s : Nat → M.obj), ∀ I,
      φ.holds M.mem (push I s) ↔ ∀ K a H, CountableIn M I → CountableIn M K →
        Rows M I a → FamilyInput M I K H → Decomposition M I K a H := by
  apply D.formula
  unfold FamilyInput
  repeat' first | with_reducible apply d_output | with_reducible apply d_decomposition | fb1
end IU222FO
