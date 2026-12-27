import IU862Lebesgue
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

/-- An ultrafilter containing every cone projects by the identity to
the native Martin law. -/
theorem projects_of_all_cones {L W : M.obj} (l : Ultra M (Deg M) L)
    (m : Martin M L) (w : Ultra M (Deg M) W)
    (h : ∀ a : Real M, Big M W (Below M (degree a))) :
    Projects M (Deg M) W (Deg M) L := by
  have up : ∀ A, M.mem A L → M.mem A W := by
    intro A g
    obtain ⟨a,t⟩ := (m A (l.sub g)).mp g
    apply (w.big_iff (l.sub g)).mp
    apply w.mono (h a)
    intro d hd k
    obtain ⟨x,rfl⟩ := (deg_spec _).mp hd
    exact t x ((below_iff a x).mp k)
  obtain ⟨f,g,e⟩ := realize (Deg M) (Deg M) (fun d => d) (V.root M) (fun _ x => x)
  refine ⟨f,g,fun A s => ?_⟩
  have v : inv M (Deg M) f A = A := by
    apply M.ext
    intro x
    rw [inv_spec]
    exact ⟨fun t => (e x t.1) ▸ t.2,fun t => ⟨s x t,by rwa [e _ (s _ t)]⟩⟩
  rw [v]
  refine ⟨up _,fun y => ?_⟩
  rcases l.2.2.2.2 A s with d|⟨B,b,n⟩
  · exact d
  · have bad := w.combine (r := fun _ => False) ((w.big_iff s).mpr y)
      ((w.big_iff (l.sub b)).mpr (up _ b)) (fun i _ a b' => n i b' a)
    exact (w.witness bad).choose_spec.2.elim

/-- Strictness forces one fixed real to be missed almost everywhere.
Above the same real the map also fails to dominate the input. -/
theorem strict_misses {L W f : M.obj} (l : Ultra M (Deg M) L)
    (m : Martin M L) (s : Strict M (Deg M) L (Deg M) W)
    (g : Maps M (Deg M) (Deg M) f) (p : Pushes M (Deg M) L (Deg M) W f) :
    ∃ a b : Real M, ∀ x, TLe b x →
      ¬ Below M (degree a) (read M f (degree x)) ∧
      ¬ Below M (degree x) (read M f (degree x)) := by
  have n : ¬ ∀ a : Real M, Big M W (Below M (degree a)) :=
    fun h => s.2.2 (projects_of_all_cones l m s.1 h)
  obtain ⟨a,k⟩ := not_forall.mp n
  have d := dBelow (V.const (degree a)) (V.root M)
  have v := (s.1.decide d).resolve_left k
  have t := (big_pull l s.1 g p d.neg).mp v
  obtain ⟨b,u⟩ := (cone_big l m (dBelow (V.const (degree a)) ((V.const f).rd (V.root M))).neg).mp t
  refine ⟨a,join a b,fun x hx => ⟨u x ((join_r _ _).trans hx),?_⟩⟩
  intro above
  obtain ⟨y,e⟩ := (deg_spec _).mp (g.2 _ ((deg_spec _).mpr ⟨x,rfl⟩))
  apply u x ((join_r _ _).trans hx)
  rw [e] at above ⊢
  exact (below_iff a y).mpr (((join_l _ _).trans hx).trans ((below_iff _ _).mp above))

/-- Against each candidate law, a positive compact set whose entire
degree image is avoided by the map on some cone. The cone may depend
on the candidate and the closed set. -/
def ClosedEscape (M : Model.{u}) (f : M.obj) : Prop :=
  ∀ μ, BorelProbability M μ →
    ∃ K, M.mem K (ActualBorel M) ∧ ModelOpen M (ClopenDiff M (C M) K) ∧
      read M μ K ≠ M.empty ∧ ∃ b : Real M, ∀ x, TLe b x →
        ∀ y : Real M, M.mem y.v K → degree y ≠ read M f (degree x)

theorem closed_escape_iff {L W f : M.obj} (ad : AD M) (l : Ultra M (Deg M) L)
    (m : Martin M L) (w : Ultra M (Deg M) W)
    (g : Maps M (Deg M) (Deg M) f) (p : Pushes M (Deg M) L (Deg M) W f) :
    ClosedEscape M f ↔ ¬ ∃ μ, BorelProbability M μ ∧ RowRepresentsDegreeLaw M μ W := by
  have image (K : M.obj) :
      Big M W (fun d => ∃ x : Real M, M.mem x.v K ∧ degree x = d) ↔
        ∃ b : Real M, ∀ x, TLe b x → ∃ y : Real M, M.mem y.v K ∧ degree y = read M f (degree x) := by
    rw [big_pull l w g p (dDegreeImageOfTape K)]
    apply cone_big l m
    apply D.exR
    let y := RV.view (V.last (base M))
    exact (y.v.mem (V.const K)).and ((V.degree y).eq ((V.const f).rd (V.root M).up))
  constructor
  · rintro h ⟨μ,t,r⟩
    obtain ⟨K,k,o,v,b,n⟩ := h μ t
    obtain ⟨c,u⟩ := (image K).mp (positive_images_of_representation t w r K k o v)
    obtain ⟨x,hx,e⟩ := u _ (join_r b c)
    exact n _ (join_l _ _) x hx e
  · intro no μ t
    have z : ¬ PositiveImages M μ W :=
      fun i => no ⟨μ,t,(represents_iff_positive_images ad t w).mpr i⟩
    obtain ⟨K,bad⟩ := not_forall.mp z
    obtain ⟨k,v⟩ := not_imp.mp bad
    obtain ⟨o,v⟩ := not_imp.mp v
    obtain ⟨h,v⟩ := not_imp.mp v
    have miss := (w.decide (dDegreeImageOfTape K)).resolve_left v
    have u := (big_pull l w g p (dDegreeImageOfTape K).neg).mp miss
    have d : D (base M) (fun d => ∃ y : Real M, M.mem y.v K ∧ degree y = read M f d) := by
      apply D.exR
      let y := RV.view (V.last (base M))
      exact (y.v.mem (V.const K)).and ((V.degree y).eq ((V.const f).rd (V.root M).up))
    obtain ⟨b,e⟩ := (cone_big l m d.neg).mp u
    exact ⟨K,k,o,h,b,fun x hx y hy eq => e x hx ⟨y,hy,eq⟩⟩

def PredecessorEscape (M : Model.{u}) (L : M.obj) : Prop :=
  ∃ W f, Strict M (Deg M) L (Deg M) W ∧ PointFree M W ∧
    Maps M (Deg M) (Deg M) f ∧ Pushes M (Deg M) L (Deg M) W f ∧
    (∃ a b : Real M, ∀ x, TLe b x →
      ¬ Below M (degree a) (read M f (degree x)) ∧
      ¬ Below M (degree x) (read M f (degree x))) ∧
    ClosedEscape M f

theorem no_escape_iff {L : M.obj} (ad : AD M)
    (l : Ultra M (Deg M) L) (m : Martin M L) :
    ¬ PredecessorEscape M L ↔
      ∀ W, Strict M (Deg M) L (Deg M) W →
        ∃ μ, BorelProbability M μ ∧ RowRepresentsDegreeLaw M μ W := by
  constructor
  · intro no W s
    obtain ⟨f,g,p⟩ := s.2.1
    exact byContradiction (fun n => no ⟨W,f,s,pointfree_of_unrepresented s.1 n,g,p,
      strict_misses l m s g p,(closed_escape_iff ad l m s.1 g p).mpr n⟩)
  · rintro r ⟨W,f,s,_,g,p,_,h⟩
    exact (closed_escape_iff ad l m s.1 g p).mp h (r W s)

end IU862.Native.Bridge
end
