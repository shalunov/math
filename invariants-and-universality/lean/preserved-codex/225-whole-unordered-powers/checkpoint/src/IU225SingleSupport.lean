import IU225Projection
import S223Capture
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

/-- An empty member of the active family contributes exactly one
fixed *set* of degrees, possibly of internal cardinality greater than one.
If it is absent there is no contribution from the padded map at ∅. -/
def contribution (M : Model.{u}) (p L K : M.obj) :=
  if M.mem M.empty L then IU222FO.Piece M p K M.empty M.empty else M.empty

theorem read_partition {L K : M.obj} (g : FiniteOutput A F)
    (w : IU222FO.Fixed M (nativeSites A) L K Z)
    {r : Real M} (h : IU222FO.Partition M (nativeSites A) (nativeBases A) (graphMap M F)
      L K Z (stripeDraw A r)) (v : Draw A r a) :
    (∀ s, M.mem s L ↔ ∃ t, Value M F a t ∧ roots A a t = s) ∧
    (∀ t, M.mem t (contribution M (nativeBases A) L K) ↔
      Value M F a t ∧ roots A a t = M.empty) := by
  let p := nativeBases A
  let u := stripeDraw A r
  let out := IU222FO.Output M (nativeSites A) p (graphMap M F) u
  have eq (d) : M.mem d out ↔ Value M F a d := by
    unfold out p u IU222FO.Output
    rw [sameDraw v,graph_read g v.1 v.rows]
  have exactRoot (d) (hd : M.mem d out) :
      IU222FO.Exact M (nativeSites A) (roots A a d) p u d := by
    obtain ⟨t,rfl⟩ := ((graph_finite g) _ (IU222FO.draw_degrees _ _ _ _)).2 d hd
    exact rootsExact v t
  have readPiece (s) (hs : M.mem s L) (d) :
      M.mem d (IU222FO.Piece M p K u s) ↔ Value M F a d ∧ roots A a d = s := by
    rw [(h.2.2 s hs).2 d]
    constructor
    · rintro ⟨m,e⟩
      exact ⟨(eq d).mp m,IU222FO.exact_unique (exactRoot d m) e⟩
    rintro ⟨m,e⟩
    have hd := (eq d).mpr m
    exact ⟨hd,e ▸ exactRoot d hd⟩
  have attained (s) : M.mem s L ↔ ∃ t, Value M F a t ∧ roots A a t = s := by
    constructor
    · intro hs
      obtain ⟨e,k⟩ := (h.2.2 s hs).1.1
      exact ⟨_,(readPiece s hs _).mp ((k _).mpr ⟨0,(w.2 s hs).2.2.2,rfl⟩)⟩
    rintro ⟨t,ht,rfl⟩
    obtain ⟨s,hs,m⟩ := (h.1 t).mp ((eq t).mpr ht)
    rw [((readPiece s hs t).mp m).2]
    exact hs
  refine ⟨attained,fun t => ?_⟩
  unfold contribution
  split
  next hs =>
    have e : IU222FO.draw M M.empty p M.empty = IU222FO.draw M M.empty p u :=
      IU222FO.draw_congr fun i hi => (M.empty_spec i hi).elim
    have k := readPiece M.empty hs t
    unfold IU222FO.Piece IU222FO.Output at k
    rw [← e] at k
    exact k
  next hs => exact ⟨fun m => (M.empty_spec _ m).elim,
    fun k => (hs ((attained _).mpr ⟨t,k⟩)).elim⟩

/-- Pass from the singleton-family projection to the existing native
receiver. No choice of representatives, including for the empty head. -/
theorem single_of_unordered (ad : AD M) (k : IU222FO.Unordered M) : SingleMap M := by
  intro A R h
  obtain ⟨L,K,Z,w,p⟩ := project_one k (graph_finite h)
  obtain ⟨n,b⟩ := headBound w.1 (fun s hs => (w.2 s hs).1.2)
  refine ⟨L,contribution M (nativeBases A) L K,n,b,?_⟩
  have good := numbered_typical_to_full ad (native_numbered A)
    (P:=IU222FO.Partition M (nativeSites A) (nativeBases A) (graphMap M R) L K Z)
    (fun u => IU222FO.d_partition (V.const _) (V.const _) (V.const _) (V.const _)
      (V.const _) (V.const _) (IU221FO.sampleD u _ _)) p
  exact good.mono fun _ g _ v => read_partition h w g v

theorem single_of_finite_slices (ad : AD M) (s : IU222FO.FiniteSlices M) : SingleMap M :=
  single_of_unordered ad (IU222FO.unordered_conditional M (IU222FO.fair_facts_of_ad M ad)
    s (fun _ c => IU223FO.Lists.capture_of_ad ad c))

end IU225.Necessity
