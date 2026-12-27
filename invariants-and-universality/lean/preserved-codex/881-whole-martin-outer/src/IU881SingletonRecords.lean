import IU881MaskedRecords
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
def singletonRecords :=
  conullAt d (soundInput d) ∧
  (∀ a, BTest M (recordTag d a)) ∧
  (∀ x, soundInput d x → lo (tagOf d x) = bit x 0 ∧
     readTag d (observes d x) (tagOf d x) = x ∧ ¬TLe d.p (observes d x)) ∧
  (∀ x z, soundInput d x → soundInput d z → observes d x = observes d z →
     tagOf d x = tagOf d z → x = z) ∧
  (∀ z : Real M, wordTable M (IU882.C M) (fun i => (degreeRecord d z i).v) ∧
    ∀ x, soundInput d x → TLe (observes d x) z → ∃ a : N M,
      IU823FO.read M (degreeList d z) a.v = x.v ∧ ∀ i, bit (columnList d z) (cp a i) = bit x i) ∧
  (∀ T₀, childList M T₀ → (∀ i, coordinatePair M (T₀ i)) → ∀ h k : N M,
    ∃ U T n, smallWindow M d.μ U k ∧ ∀ x, ¬ IU821FO.OpenAt U 0 x → correctAt d T₀ h T n x) ∧
  regularDraw M d.μ (shadow d.p) ∧
  (∀ x, wavefront d.p x (shadow d.p x) 0 ∧
    bx (lo (tagOf d x)) (lo (tagOf d (shadow d.p x))) = bit d.p 0 ∧
    (soundInput d x → soundInput d (shadow d.p x) →
      degree (observes d x) = degree (observes d (shadow d.p x)) ∧
      ¬ TLe d.p (join (observes d x) (observes d (shadow d.p x)))))

theorem singleton_records (ad : AD M) (r : revealedSystem d) : singletonRecords d :=
  ⟨good_records d r,record_test d ad,fun x h =>
    ⟨tag_leading d x,readTag_exact d h.2,sound_excludes d h⟩,
    fun _ _ a b => tag_injective d a.2 b.2,
    fun z => ⟨degreeList_table d z,fun _ t => degree_recovery d t.2⟩,
    fun _ w v => finite_child_table d ad r w v,shadow_law d.m d.p,
    fun x => ⟨initial_front _ x,tag_front d (initial_front _ x),shadow_pair d⟩⟩

theorem observation_singleton_records (ad : AD M) (e : obstructs p G B) :
    ∃! μ, ∃ h : NativeFair M μ, blockComparison (M:=M) ⟨G,B,μ,p,h,e⟩ ∧
      jointGap (M:=M) ⟨G,B,μ,p,h,e⟩ ∧ straightSystems (M:=M) ⟨G,B,μ,p,h,e⟩ ∧
      choiceSystems (M:=M) ⟨G,B,μ,p,h,e⟩ ∧ revealedSystem (M:=M) ⟨G,B,μ,p,h,e⟩ ∧
      singletonRecords (M:=M) ⟨G,B,μ,p,h,e⟩ := by
  obtain ⟨μ,⟨h,b,y,s,t,r⟩,w⟩ := observation_revealed_tail ad e
  refine ⟨μ,⟨h,b,y,s,t,r,singleton_records _ ad r⟩,?_⟩
  rintro ν ⟨m,a,g,f,u,v,_⟩
  exact w ν ⟨m,a,g,f,u,v⟩
end IU881.Freeze.Block.Fourier
