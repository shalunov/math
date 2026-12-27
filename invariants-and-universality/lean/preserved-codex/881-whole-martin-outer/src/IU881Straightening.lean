import IU881Anchor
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

def realSequence (M : Model.{u}) (T : N M → M.obj) :=
  wordTable M (NumberCuts M) T ∧ (∀ n, M.sub (T n) (CutOne M)) ∧
  ∃ r : Real M, ∀ (n : N M) (q : QPos M),
    M.mem (cp n (cp q.num q.den)).v r.v ↔ cutHas (T n) q

theorem process_code (g : Process M Z₁) (x : Real M) :
    realSequence M (fun n => Z₁ n x) := by
  let i := Num.norm (V.root M)
  obtain ⟨R,e⟩ := sep M.omega ((qReadV i.hi.v).mem (g.code i.lo (RV.const x)))
  refine ⟨path_row g.code g.unit x,fun n => (g.unit n).b x,⟨R,fun _ h => ((e _).mp h).1⟩,?_⟩
  intro n q
  change M.mem (cp n (cp q.num q.den)).v R ↔ _
  rw [e,and_iff_right (cp n (cp q.num q.den)).ok]
  simp only [asN_v,lo_cp,hi_cp]
  change cutHas (Z₁ n x) (qRead M (qCode q)) ↔ _
  rw [qRead_code]

def squaredTail (β m : Nat) (T : N M → M.obj) (x : Real M) (n : N M) :=
  starSum m (fun u => squareChange M (taggedPrice d (width M β) m u n x) (T n))

def straightAt (β m : Nat) (T : N M → M.obj) (x : Real M) :=
  (∀ u, star (width M m) u → CutSummable M
    (fun n => squareChange M (taggedPrice d (width M β) m u n x) (T n))) ∧
  CutSummable M (squaredTail d β m T x)

def deterministic (β m : Nat) (T : N M → M.obj) :=
  realSequence M T ∧ ∃ v, star (width M m) v ∧
    ∃ x : Real M, ∀ n, T n = taggedPrice d (width M β) m v n x

theorem straighten (ad : AD M) (h : systemGap d β m) (p : conullAt d (edgesFinite d β m))
    (z : 0 < width M m) :
    ∃ T, deterministic d β m T ∧ conullAt d (straightAt d β m T) := by
  obtain ⟨v,g⟩ := choose_tag z
  obtain ⟨r,f⟩ := common_anchor d ad h p z g
  let T := fun i => traceRow d β m v i r
  have o := trace_ok d ad β m v
  obtain ⟨U,w,j⟩ := conull_tags d (P:=fun u x =>
    comparableRows (sequenceAt (traceRow d β m u) x) (sequenceAt (traceRow d β m v) r))
    _ (tags_finite M m) f
  refine ⟨T,⟨process_code o r,v,g,r,fun _ => rfl⟩,U,w,fun x e => ?_⟩
  have a : Process M (fun i _ => T i) :=
    ⟨fun i _ => o.code i (RV.const _),fun i => ⟨fixedRails ((o.unit i).r.cut r),fun _ => (o.unit i).b r⟩⟩
  have y (u : N M) (s : star (width M m) u) :
      CutSummable M (fun n => squareChange M (taggedPrice d (width M β) m u n x) (T n)) :=
    (summability_metric (trace_ok d ad β m u) a x).mpr (j x e u s)
  exact ⟨y,star_series (J:=fun u n => squareChange M (taggedPrice d (width M β) m u n x) (T n)) y⟩

def straightSystems :=
  ∃ T U V, deterministic d 0 2 T ∧ deterministic d 0 4 U ∧ deterministic d 2 4 V ∧
    conullAt d (fun x => straightAt d 0 2 T x ∧ straightAt d 0 4 U x ∧ straightAt d 2 4 V x)

theorem three_straight (ad : AD M) (h : jointGap d) : straightSystems d := by
  obtain ⟨a,b,c,F,f,g⟩ := h
  obtain ⟨T,t,x⟩ := straighten d ad a ⟨F,f,fun _ v => (g _ v).1⟩ (positiveWidth M 1)
  obtain ⟨U,u,y⟩ := straighten d ad b ⟨F,f,fun _ v => (g _ v).2.1⟩ (positiveWidth M 3)
  obtain ⟨V,v,z⟩ := straighten d ad c ⟨F,f,fun _ v => (g _ v).2.2⟩ (positiveWidth M 3)
  exact ⟨T,U,V,t,u,v,conullAnd d x (conullAnd d y z)⟩

/-- The exact three systems on a common full set of the original raw law.
There is one deterministic sequence in each system, independent of the tag.
In this singleton problem the discrete observation index affects the proof
of comparison, but is not an additional lifted component. -/
theorem observation_straightening (ad : AD M) (e : obstructs p G B) :
    ∃! μ, ∃ h : NativeFair M μ, blockComparison (M:=M) ⟨G,B,μ,p,h,e⟩ ∧
      jointGap (M:=M) ⟨G,B,μ,p,h,e⟩ ∧ straightSystems (M:=M) ⟨G,B,μ,p,h,e⟩ := by
  obtain ⟨μ,⟨h,b,y⟩,r⟩ := observation_spectral_gap ad e
  exact ⟨μ,⟨h,b,y,three_straight _ ad y⟩,fun _ t => r _ ⟨t.choose,t.choose_spec.1,t.choose_spec.2.1⟩⟩
end IU881.Freeze.Block.Fourier
