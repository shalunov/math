import IU881RecordProgram
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}
open IU821FO (cylD)
open IU821FO (agreeCyl unword unword_cyl)
variable {objs : N M → M.obj} {meas : M.obj → M.obj}
variable {Φ : N M → Real M → M.obj}
variable {s₁ s₂ s₃ s₄ δ ε : SR M} {Ψ : N M → Real M → M.obj}
variable {J K L₁ L₂ : N M → SR M}
variable {r₁ r₂ : SR M}
variable {Z₁ Z₂ : N M → Real M → M.obj}
variable {R₁ : N M → N M → Real M → M.obj}
def digitSymmetric (M : Model.{u}) (ν : M.obj) :=
  ∀ k : N M, ∀ x : Real M,
  IU823FO.read M ν (TapeCylinder M (S k) (ChildTape M x k 0)) =
  IU823FO.read M ν (TapeCylinder M (S k) (ChildTape M x k 1))

theorem sample_half (y : BorelProbability M ν) (h : digitSymmetric M ν) (k : N M) (x : Real M) :
    amount M ν (TapeCylinder M k x) = 2 * amount M ν (TapeCylinder M (S k) x) := by
  have u : ChildTape M x k (bit x k) = x := by
    apply Real.by_bit; intro j
    rw [child_tape_bit,bit_bool]
    split
    · subst j; rfl
    rfl
  have l (i : N M) : inUnit M (IU823FO.read M ν (TapeCylinder M (S k) (ChildTape M x k i))) :=
    ⟨y.1.2 _ (native_borel_cylinder _ _),probability_cut_bounded y (native_borel_cylinder _ _)⟩
  unfold amount
  rw [orbit_probability_children y,← h k x,cv_add (l 0) (l 0),two_mul]
  have e : IU823FO.read M ν (TapeCylinder M (S k) (ChildTape M x k 0)) =
      IU823FO.read M ν (TapeCylinder M (S k) x) := by
    rcases two_bits x k with v|v
    · rw [v] at u; rw [u]
    rw [v] at u; rw [h k x,u]
  rw [e]

theorem sample_unique (p : NativeFair M μ) (y : BorelProbability M ν)
    (h : digitSymmetric M ν) : ν = μ := by
  have g : digitSymmetric M μ := fun k _ => orbit_fair_cylinders p (S k) _ _
  apply probability_eq_of_cylinders y p.1
  intro n x
  apply D.ind (r:=fun i => IU823FO.read M ν (TapeCylinder M i x) =
    IU823FO.read M μ (TapeCylinder M i x)) _ _ _ n
  · have v := rvTapeCylinder (Num.norm (V.root M)) (RV.const x)
    exact ((V.const ν).rd v).eq ((V.const μ).rd v)
  · rw [tapeCylinder_zero,y.2.2.1,p.1.2.2.1]
  intro i ih
  have e : amount M ν (TapeCylinder M i x) = amount M μ (TapeCylinder M i x) :=
    congrArg (cutVal M) ih
  rw [sample_half y h,sample_half p.1 g] at e
  have t : amount M ν (TapeCylinder M (S i) x) = amount M μ (TapeCylinder M (S i) x) := by
    grind only
  have z := native_borel_cylinder (S i) x
  have a : inUnit M (IU823FO.read M ν (TapeCylinder M (S i) x)) :=
    ⟨y.1.2 _ z,probability_cut_bounded y z⟩
  rw [← cv_raw a,← cv_raw ((raw_add p).unit z)]
  exact congrArg (fun s : SR M => s.pos.v) t

variable {L₀ : Real M → Real M}
def regularDraw (M : Model.{u}) (μ : M.obj) (L₀ : Real M → Real M) :=
  ∀ E, M.mem E (ActualBorel M) →
    M.mem (tapeSet M (fun x => M.mem (L₀ x).v E)) (ActualBorel M) ∧
    IU823FO.read M μ (tapeSet M (fun x => M.mem (L₀ x).v E)) = IU823FO.read M μ E

theorem fair_draw (p : NativeFair M μ) (w : tapeMaps M L₀)
    (c : ∀ k : N M, ∃ m : N M, ∀ x z, TapePrefix M m x z → TapePrefix M k (L₀ x) (L₀ z))
    (t : ∀ i, ∃ j, ∀ x, L₀ (orbitFlip j x) = orbitFlip i (L₀ x)) :
    regularDraw M μ L₀ := by
  obtain ⟨f,v,a,h⟩ := continuous_tape_graph (F:=L₀) (w (RV.view (V.root M))) c
  obtain ⟨ν,y,r⟩ := continuous_probability v a p.1
  have eq : ν = μ := by
    apply sample_unique p y
    intro k x
    obtain ⟨j,q⟩ := t k
    rw [r _ (native_borel_cylinder _ _),r _ (native_borel_cylinder _ _)]
    apply orbitFlip_mass p j (preim_borel v a (native_borel_cylinder _ _))
      (preim_borel v a (native_borel_cylinder _ _))
    intro z
    rw [IU882.inv_spec,IU882.inv_spec,h,h,q,
      and_iff_right (show M.mem z.v (IU882.C M) from (M.power_spec _ _).mpr z.sub),
      and_iff_right (show M.mem (orbitFlip j z).v (IU882.C M) from (M.power_spec _ _).mpr (Real.sub _))]
    exact orbit_child_swap k x (L₀ z)
  intro E e
  have b : tapeSet M (fun x => M.mem (L₀ x).v E) = IU882.inv M (IU882.C M) f E := by
    apply M.ext; intro z
    rw [IU882.inv_spec,tapeSet_mem (P:=fun x => M.mem (L₀ x).v E)
      (fun x => (w x).v.mem (V.const _))]
    apply and_congr_right
    intro hz
    obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp hz
    rw [h,view_eq]
  rw [b]
  exact ⟨preim_borel v a e,by rw [← r _ e,eq]⟩
end IU881.Freeze.Block.Fourier
