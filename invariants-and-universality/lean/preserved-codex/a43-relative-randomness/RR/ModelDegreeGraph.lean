import RR.ModelStatement

/-! Presentations of arbitrary degree maps inside the given model.
Only values on the degree domain matter. No choice of a real in every
output degree occurs in this conversion. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000

def MapsDegrees (M : Model.{u}) (H : M.obj) :=
  ∀ x : Real M, ∃ y : Real M, ∀ z, M.atPair H (degree x) z ↔ z = degree y

def pull (M : Model.{u}) (H : M.obj) (x : Real M) := read M H (degree x)

theorem pull_degree {H : M.obj} (h : MapsDegrees M H) : DegreeMap (pull M H) := by
  refine ⟨?_,?_,fun _ _ e => congrArg (read M H) e⟩
  · obtain ⟨s,p⟩ := replace (M.power M.omega)
      ((V.root M).ord ((V.const H).rd (V.degree (RV.view (V.root M)))))
    refine ⟨s,fun z => (p _).trans ⟨?_,?_⟩⟩
    · rintro ⟨a,i,rfl⟩
      let r : Real M := ⟨a,(M.power_spec _ _).mp i⟩
      refine ⟨r,?_⟩
      change M.ordered r.v (pull M H (view M r.v)) = _
      rw [view_eq]
    rintro ⟨x,rfl⟩
    exact ⟨x.v,(M.power_spec _ _).mpr x.sub,by rw [view_eq]; rfl⟩
  intro x
  obtain ⟨y,k⟩ := h x
  exact ⟨y,pick_spec ((k _).mpr rfl) (fun z => (k z).mp)⟩

theorem degree_graph_iff (F : Real M → M.obj) :
    DegreeMap F ↔ ∃ H, MapsDegrees M H ∧ pull M H = F := by
  constructor
  · intro f
    let v := RV.view (V.root M)
    obtain ⟨H,p⟩ := replace (M.power M.omega) ((V.degree v).ord (f.1.graph v))
    have k (x : Real M) (z : M.obj) : M.atPair H (degree x) z ↔ z = F x := by
      rw [Sets.atPair,p]
      constructor
      · rintro ⟨a,_,e⟩
        obtain ⟨l,r⟩ := op_inj (M:=M) e
        exact r.trans (f.2.2 _ _ l.symm)
      rintro rfl
      exact ⟨x.v,(M.power_spec _ _).mpr x.sub,by rw [view_eq]⟩
    refine ⟨H,fun x => ?_,funext fun x => pick_spec ((k x _).mpr rfl) (fun z => (k x z).mp)⟩
    obtain ⟨y,e⟩ := f.2.1 x
    exact ⟨y,fun z => by rw [k,e]⟩
  rintro ⟨H,h,rfl⟩
  exact pull_degree h

def GraphTheorem : Prop :=
  ∀ M : Model.{u}, AD M → DC M → ∀ H : M.obj, MapsDegrees M H →
    OnCone (Raises (pull M H)) →
    OnCone (RandomBelow (pull M H)) ∧
    (OnCone (DegreeCE (pull M H)) →
      OnCone (fun x => read M H (degree x) = degree (jump x)))

theorem graph_iff : GraphTheorem.{u} ↔ ADTheorem.{u} := by
  constructor
  · intro h M a d F f
    obtain ⟨H,t,rfl⟩ := (degree_graph_iff F).mp f
    exact h M a d H t
  exact fun h M a d H t => h M a d _ (pull_degree t)

end RR.Internal
