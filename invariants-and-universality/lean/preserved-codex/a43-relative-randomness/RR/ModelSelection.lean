import RR.ModelCone
import J821Paste
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

/-- For each *fixed* internal slice a there is an internally coded
representative on a conull domain. No simultaneous choice over slices. -/
theorem slice_selection (ad : AD M) {F : Real M → M.obj} (f : DegreeMap F)
    {a : Real M → Real M} (h : Field (fun t => (a t).v)) :
    ∃ (g : Real M → Real M) (C E : Real M), Field (fun t => (g t).v) ∧
      (∀ t, Reads C t (g t)) ∧ Small E ∧
      (∀ t, ¬ AllOpen E t → F (a t) = degree (g t)) ∧
      (∀ t u, ¬ AllOpen E t → ¬ AllOpen E u →
        degree (a t) = degree (a u) → degree (g t) = degree (g u)) := by
  let X := M.power M.omega
  let P := fun z => ∃ t y : Real M, z = M.ordered t.v y.v ∧ F (a t) = degree y
  have d : D (base M) P := by
    apply D.exR;apply D.exR
    let t := (RV.view (V.last (base M))).up
    let y := RV.view (V.last (base M).up)
    have v : RV (base M).up.up (fun z => a (view M z.1.2)) := h.graph t
    exact ((V.root M).up.up.eq (t.v.ord y.v)).and ((f.1.graph v).eq (V.degree y))
  obtain ⟨R,e⟩ := sep (M.power (M.power X)) d
  have m : ∀ z, M.mem z R ↔ P z := by
    intro z
    rw [e]
    refine ⟨And.right,fun p => ⟨?_,p⟩⟩
    obtain ⟨t,y,rfl,_⟩ := p
    exact pair_bound ((M.power_spec _ _).mpr t.sub) ((M.power_spec _ _).mpr y.sub)
  have b : Typed M R := by
    intro z l
    obtain ⟨t,y,rfl,_⟩ := (m z).mp l
    exact ⟨_,_,rfl⟩
  have q : Total M R := by
    intro t
    obtain ⟨y,l⟩ := f.2.1 (a t)
    exact ⟨y,(m _).mpr ⟨t,y,rfl,l⟩⟩
  obtain ⟨G,C,E,w,s,v⟩ := printed_local_selection_measure_821 M ad R b q
  let g := fun t => (w.2.1 t).choose
  have u (t) : Rel G t (g t) := (w.2.1 t).choose_spec
  have p (t) : Reads C t (g t) := (read_rel w.1).mp (u t)
  have l : Field (fun t => (g t).v) := by
    refine ⟨G,fun z => ?_⟩
    rw [w.1]
    constructor
    · rintro ⟨t,y,rfl,b⟩
      exact ⟨t,by rw [reads_unique b (p t)]⟩
    rintro ⟨t,rfl⟩
    exact ⟨t,_,rfl,p t⟩
  have j (t) (b : ¬AllOpen E t) : F (a t) = degree (g t) := by
    obtain ⟨t',y',r,w'⟩ := (m _).mp (v t _ b (u t))
    obtain ⟨i,j⟩ := op_inj (M:=M) r
    rwa [Real.ext j,Real.ext i]
  exact ⟨g,C,E,l,p,s,j,fun t r b y z =>
    (j t b).symm.trans ((f.2.2 _ _ z).trans (j r y))⟩

end RR.Internal
