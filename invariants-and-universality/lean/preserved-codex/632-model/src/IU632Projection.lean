import IU632Mixed

/-! The two ordinal-valued maps are internal and fixed independently of the
full ordinal subfamily to which they will later be applied. -/
namespace InvariantsUniversality.Chapter6.InternalJ
open IU823FO
noncomputable section
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500

def Stable (n : N M) (κ W R : M.obj) :=
  ∀ t, High n κ t → ∀ u v, Respects n κ R t u → Respects n κ R t v →
    project M κ (read M W u) = project M κ (read M W v)

/-- Materialize a partial single-valued relation as a total internal graph,
using zero at the inputs without any prescribed value. -/
private theorem total_projection {κ S : M.obj} {P : M.obj → Prop} (hz : M.mem M.empty κ)
    (hS : ∀ x, M.mem x S ↔ P x) (L : M.obj → M.obj → Prop)
    (dl : D (base M).up (fun z => L z.1 z.2))
    (mem : ∀ x y, L x y → M.mem y κ)
    (unique : ∀ x, P x → ∀ y z, L x y → L x z → y = z) :
    ∃ f, graph M.mem f P (fun y => M.mem y κ) ∧
      ∀ x y, P x → L x y → app M.mem f x y := by
  let F := fun x => pick M.empty (L x)
  have d : V (base M) F := V.pick (r:=L) (V.const _) dl
  have typed (x) : M.mem (F x) κ := by
    rcases (pick_iff M.empty (L x) (F x)).mp rfl with ⟨h,_⟩|⟨e,_⟩
    · exact mem x _ h
    · rwa [e]
  obtain ⟨f,hf,he⟩ := graph_exists_on (M:=M) S (B:=fun y => M.mem y κ) d
    (fun x _ => typed x)
  have eq : (fun x => M.mem x S) = P := funext fun x => propext (hS x)
  rw [eq] at hf
  refine ⟨f,hf,?_⟩
  intro x y hx h
  have e : F x = y := pick_spec h (fun z hz => unique x hx z y hz h)
  exact e ▸ he x ((hS x).mpr hx)

theorem projection {n : N M} {κ W R d : M.obj} (hk : M.Ordinal κ)
    (hz : M.mem M.empty κ) (st : Stable n κ W R)
    (hd : graph M.mem d (fun x => M.mem x κ) (fun x => M.mem x κ)) :
    ∃ f g, Roster n κ f g ∧
      (∀ (r : Real M) Y u, Low n κ Y → MixedCode n κ Y r u →
        app M.mem f (M.ordered r.v Y) (read M d (project M κ (read M W u)))) ∧
      (∀ t u, High n κ t → Respects n κ R t u →
        app M.mem g t (read M d (project M κ (read M W u)))) := by
  let value := fun u => read M d (project M κ (read M W u))
  have typed (u) : M.mem (value u) κ := by
    obtain ⟨a,⟨ha,h⟩,_⟩ := hd.2 _ (project_mem hz (read M W u))
    unfold value
    rwa [read_spec hd h]
  let L := fun x y => ∃ r : Real M, ∃ Y u, x = M.ordered r.v Y ∧
    MixedCode n κ Y r u ∧ y = value u
  have dl : D (base M).up (fun z => L z.1 z.2) := by
    unfold L value
    repeat' first | with_reducible apply d_mixed n κ | with_reducible apply v_project | fo5
  obtain ⟨S,hS⟩ := low_set n κ
  obtain ⟨f,hf,ef⟩ := total_projection hz hS L dl (by
    rintro _ _ ⟨_,_,u,_,_,rfl⟩
    exact typed u) (by
    rintro _ _ _ _ ⟨r,Y,u,rfl,hu,rfl⟩ ⟨s,Z,v,e,hv,rfl⟩
    obtain ⟨er,rfl⟩ := op_inj (M:=M) e
    obtain rfl := Real.ext er
    exact congrArg value (mixed_unique hk hu hv))
  let H := fun t y => ∃ u, Respects n κ R t u ∧ y = value u
  have dh : D (base M).up (fun z => H z.1 z.2) := by
    unfold H value Respects Fills InjTuple graph ExistsUnique
    simp only [app_iff,op_iff]
    repeat' first | with_reducible apply v_rowValue | with_reducible apply v_project | fo1
  obtain ⟨T,hT⟩ := high_set n κ
  obtain ⟨g,hg,eg⟩ := total_projection hz hT H dh (by
    rintro _ _ ⟨u,_,rfl⟩
    exact typed u) (by
    rintro t ht _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact congrArg (read M d) (st t ht u v hu hv))
  refine ⟨f,g,⟨hf,hg⟩,?_,?_⟩
  · intro r Y u hl hm
    exact ef _ _ ⟨r.v,Y,(M.power_spec _ _).mpr r.sub,hl,rfl⟩ ⟨r,Y,u,rfl,hm,rfl⟩
  · intro t u ht hu
    exact eg _ _ ht ⟨u,hu,rfl⟩

end
end InvariantsUniversality.Chapter6.InternalJ
