import IU632Data
import IU632Compose

/-! A full quotient subset supplies a single internal map from Cantor space
to classes. Its fibers are exactly the classes of eventual equality. -/
namespace InvariantsUniversality.Chapter6.InternalJ
open IU823FO IU823FO.TraceP
universe u
variable {M : Model.{u}}

def LiftRelation (M : Model.{u}) (R : M.obj) :=
  graph M.mem R (fun x => M.mem x (cantor M)) (fun b => M.mem b (quot M)) ∧
    ∀ x y : Real M, read M R x.v = read M R y.v ↔ E0 x y

/-- Compose the quotient projection with the internal bijection witnessing
fullness. No choice of a representative of an image class is involved. -/
theorem lift_relation {s : M.obj} (h : full M.mem s (quot M)) :
    ∃ R, LiftRelation M R ∧ ∀ x : Real M, M.mem (read M R x.v) s := by
  obtain ⟨hs,f,hf,bij⟩ := h
  have mq (x : Real M) : M.mem (cls x) (quot M) := (mem_quot M _).mpr ⟨x,rfl⟩
  have act (x : Real M) :
      M.mem (read M f (cls x)) s ∧ app M.mem f (cls x) (read M f (cls x)) := by
    obtain ⟨y,⟨hy,ap⟩,_⟩ := hf.2 _ (mq x)
    rw [read_spec hf ap]
    exact ⟨hy,ap⟩
  have defn : V (base M) (fun t => read M f (cls (view M t))) :=
    (V.const f).rd (v_cls (RV.view (V.root M)))
  obtain ⟨R,hR,hap⟩ := graph_exists_on (cantor M) (B:=fun b => M.mem b (quot M))
    defn (fun t _ => hs _ (act (view M t)).1)
  have comp (x : Real M) : read M R x.v = read M f (cls x) := by
    rw [read_spec hR (hap _ ((M.power_spec _ _).mpr x.sub)),view_eq]
  refine ⟨R,⟨hR,?_⟩,fun x => by rw [comp]; exact (act x).1⟩
  intro x y
  rw [comp,comp,← cls_eq]
  constructor
  · intro eq
    exact (bij _ (act y).1).unique ⟨mq x,eq ▸ (act x).2⟩ ⟨mq y,(act y).2⟩
  · exact congrArg (read M f)

/-- Every representative of an image class is in the union of the subset. -/
theorem lift_mem {s R : M.obj} (hs : ∀ x : Real M, M.mem (read M R x.v) s)
    (x y : Real M) (h : cls y = read M R x.v) : M.mem y.v (M.sUnion s) :=
  (M.union_spec _ _).mpr ⟨cls y,h.symm ▸ hs x,cls_self y⟩

end InvariantsUniversality.Chapter6.InternalJ
