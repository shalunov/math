import IU862Reduction
import IU851Representation
import IU881Index
import J821Masks

/-! The actual degree projection on binary tapes and its model-internal fibres. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Client
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem ultra851 {X W : M.obj} (w : Ultra M X W) : IU851.Ultra M X W := by
  refine ⟨fun A a => (M.power_spec _ _).mpr (w.sub a),w.top,w.bot,
    fun _ _ a h t => w.up a t h,?_,?_⟩
  · intro A B a b
    exact w.2.2.2.1 A B _ a b
      (fun x h => w.sub a x ((IU851.mem_meet _ _ _).mp h).1)
      (fun _ r s => (IU851.mem_meet _ _ _).mpr ⟨r,s⟩)
  intro A h
  rcases w.2.2.2.2 A h with t|⟨B,b,n⟩
  · exact .inl t
  exact .inr (w.up b (fun _ s => ((IU851.mem_compl _ _ _).mp s).1)
    (fun x s => (IU851.mem_compl _ _ _).mpr ⟨w.sub b _ s,n x s⟩))

def ProjectsDegree (M : Model.{u}) (q : M.obj) :=
  IU851.Surjection M (Deg M) q ∧ ∀ x : Real M, read M q x.v = degree x

theorem degree_graph (M : Model.{u}) : ∃ q, ProjectsDegree M q := by
  obtain ⟨q,g,e⟩ := IU882.realize (C M) (Deg M) (fun x => degree (view M x))
    (V.degree (RV.view (V.root M))) (fun _ _ => (deg_spec _).mpr ⟨_,rfl⟩)
  have t (x : Real M) : read M q x.v = degree x := by
    rw [e _ ((C_spec _).mpr ⟨x,rfl⟩),view_eq]
  refine ⟨q,⟨g,?_⟩,t⟩
  intro d h
  obtain ⟨x,rfl⟩ := (deg_spec _).mp h
  exact ⟨_,(C_spec _).mpr ⟨x,rfl⟩,t x⟩

/-- A least program index is used only after fixing a representative of the
one degree under consideration. No section of the quotient is chosen. -/
theorem fibre_indices {q : M.obj} (e : ProjectsDegree M q) :
    IU851.CountableFibres M (Deg M) q := by
  intro d hd
  obtain ⟨x,rfl⟩ := (deg_spec _).mp hd
  let p := fun y i => (IU881.downReal M x i).v = y
  let code := fun y => (IU821FO.minim (p y)).v
  have v : V (base M) code :=
    (IU821FO.minD (P:=p) ((IU881.downV (RV.const x)
      (Num.norm (V.last (base M)))).v.eq (V.root M).up)).v
  have recovers (y) (h : M.mem y (IU851.fibre M q (degree x))) :
      (IU881.downReal M x (IU821FO.minim (p y))).v = y := by
    obtain ⟨a,b⟩ := (IU851.mem_fibre _ _ _).mp h
    obtain ⟨z,rfl⟩ := (C_spec _).mp a
    rw [e.2] at b
    obtain ⟨i,hi⟩ := IU881.down_surj ((degree_eq _ _).mp b).1
    exact (IU821FO.min_spec (P:=p z.v)
      (fun n => (IU881.downV (RV.const x) n).v.eq (V.const _))
      ⟨i,congrArg Real.v hi⟩).1
  obtain ⟨f,g,r⟩ := IU882.realize (IU851.fibre M q (degree x)) M.omega code v
    (fun y _ => (IU821FO.minim (p y)).ok)
  refine ⟨f,g,fun y z a b h => ?_⟩
  rw [r _ a,r _ b] at h
  exact (recovers _ a).symm.trans ((congrArg (fun i => (IU881.downReal M x i).v)
    (N.ext h)).trans (recovers _ b))

end IU862.Client
end
