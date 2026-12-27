import IU881TracePrefixes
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
theorem byRecord_bit (ad : AD M) (i b : N M) : byRecord d (fun x => bit x i = b) := by
  let P := fun a x => traceAt d (lo a) (S i) (hi a) x ∧ bool (look (hi a) i) = b
  have c : tapeSequence M P := fun a w => (traceV d a.lo (Num.const _) a.hi w).and
    ((a.hi.look (Num.const i)).bool.eq (Num.const b))
  have r (a : N M) : byRecord d (P a) :=
    (trace_resolution d ad (lo a) (S i) (hi a)).conj (trivial_test d (n:=0) (fun _ _ _ => Iff.rfl))
  have v (a : N M) : BTest M (P a) := (trace_test d ad _ _ _).conj (test_const M _)
  have h (x : Real M) (a : N M) :
      bool (look (digit x (lo (hi a) +ₘ S i)) i) = bit x i := by
    have y : i < digitDepth (lo (hi a) +ₘ S i) :=
      tll (next _) (ll (leQ _ _) (start_grows 0 (positiveWidth M 1) _))
    rw [digit,Cyl,look_tab (bitIn x) y,bit_bool]
  apply (byRecord_ex d c v r).congr
  intro x f
  constructor
  · rintro ⟨a,⟨_,l⟩,t⟩
    rw [← h x (lo a),l,t]
  intro l
  refine ⟨cp (tagOf d x) (digit x (lo (hi (tagOf d x)) +ₘ S i)),?_⟩
  unfold P; rw [lo_cp,hi_cp,h,l]
  exact ⟨⟨⟨f,rfl⟩,rfl⟩,rfl⟩

theorem byRecord_cylinder (ad : AD M) (n : N M) (z : Real M) :
    byRecord d (fun x => M.mem x.v (TapeCylinder M n z)) := by
  let P := fun i (x : Real M) => i < n ∧ ¬bit x i = bit z i
  have c : tapeSequence M P := fun i v =>
    (i.lt (Num.const _)).and ((v.bit.call i).eq ((RV.const z).bit.call i)).neg
  have p (i) : BTest M (P i) := (test_const M _).conj (slot_test _ _).neg
  have r (i) : byRecord d (P i) := (trivial_test d (P₁:=fun _ => i < n) (n:=0)
    (fun _ _ _ => Iff.rfl)).conj (byRecord_bit d ad _ _).neg
  apply (byRecord_ex d c p r).neg.congr
  intro x _
  rw [tapeCylinder_spec,view_eq,and_iff_right (show M.mem x.v (IU882.C M) from (M.power_spec _ _).mpr x.sub)]
  exact ⟨fun t i h => (byContradiction (fun g => t ⟨i,h,g⟩) : bit x i = bit z i).symm,
    fun h ⟨i,y,e⟩ => e (h i y).symm⟩

theorem byRecord_borel (ad : AD M) (a : M.mem E (ActualBorel M)) :
    byRecord d (fun x => M.mem x.v E) :=
  byRecord_sigma d (J₀:=id) (fun h => h) (fun _ => test_mem) (byRecord_cylinder d ad) a

theorem byRecord_test (ad : AD M) {P₁ : Real M → Prop} (t : BTest M P₁) :
    byRecord d P₁ :=
  (byRecord_borel d ad t.borel).congr (fun _ _ => tapeSet_real t.code _)
end IU881.Freeze.Block.Fourier
