import IU881BlockMotion
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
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

def matchesLevel (M : Model.{u}) (μ ν : M.obj) (k : N M) :=
  ∀ x : Real M, read M μ (TapeCylinder M k x) = read M ν (TapeCylinder M k x)

theorem matchesD (μ ν : M.obj) (u : Num A i) :
    D A (fun t => matchesLevel M μ ν (i t)) := by
  apply D.allR
  have v := rvTapeCylinder u.up (RV.view (V.last A))
  exact ((V.const μ).rd v).eq ((V.const ν).rd v)

theorem matches_down (p : BorelProbability M μ) (q : BorelProbability M ν)
    (g : matchesLevel M μ ν n) (h : k ≤ n) : matchesLevel M μ ν k := by
  have r : n < plus k (S n) := by rw [ps]; exact ltS.mpr (leQ _ _)
  obtain ⟨i,_,rfl⟩ := (split_sum k (S n) n r).resolve_left (fun u => ir _ (llt h u))
  revert g
  apply D.ind (r:=fun j => matchesLevel M μ ν (plus k j) → matchesLevel M μ ν k) _ _ _ i
  · exact (matchesD _ _ ((Num.const _).add (Num.norm (V.root M)))).imp (matchesD _ _ (Num.const _))
  · rw [p0]
    exact id
  intro j y z
  apply y
  rw [ps] at z
  intro x
  rw [orbit_probability_children p,orbit_probability_children q,z,z]

variable (T₁ : Motion l m)

def Motion.pull (E : M.obj) := tapeSet M (fun x => M.mem (T₁.go x).v E)

theorem Motion.mem (E : M.obj) (x : Real M) :
    M.mem x.v (T₁.pull E) ↔ M.mem (T₁.go x).v E :=
  tapeSet_real (P:=fun z => M.mem (T₁.go z).v E) (fun v => (T₁.code v).v.mem (V.const _)) _

theorem Motion.law (p : NativeFair M μ) (u : M.mem E (ActualBorel M)) :
    M.mem (T₁.pull E) (ActualBorel M) ∧ read M μ (T₁.pull E) = read M μ E := by
  obtain ⟨g,v,c,h⟩ := T₁.continuous
  obtain ⟨ν,f,r⟩ := continuous_probability v c p.1
  have eq : ν = μ := by
    apply probability_eq_of_cylinders f p.1
    intro k
    apply matches_down f p.1 _ (start_grows l T₁.pos k)
    intro x
    rw [r _ (native_borel_cylinder _ _),T₁.cylinder h]
    exact orbit_fair_cylinders p _ _ _
  have e : T₁.pull E = IU882.inv M (IU882.C M) g E := by
    apply M.ext
    intro z
    rw [IU882.inv_spec,Motion.pull,tapeSet_mem (P:=fun x => M.mem (T₁.go x).v E)
      (fun x => (T₁.code x).v.mem (V.const _))]
    apply and_congr_right
    intro hz
    obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp hz
    rw [h,view_eq]
  rw [e]
  exact ⟨preim_borel v c u,by rw [← r _ u,eq]⟩

theorem Motion.full (p : NativeFair M μ) (e : fullEvent M μ E) :
    fullEvent M μ (T₁.pull E) :=
  ⟨(T₁.law p e.1).1,(T₁.law p e.1).2.trans e.2⟩

def eligible :=
  ∃ U, fullEvent M d.μ U ∧ ∀ x : Real M, M.mem x.v U →
    degree (join d.p x) = degree (join d.p (T₁.go x))

theorem eligible_shear (f : Lines l (width M m) a b) {t : N M} (v : t = 0 ∨ t = 1) :
    eligible d (signedShear f v) :=
  ⟨IU882.C M,⟨(actualBorel_sigma _).2.1,d.m.1.2.2.1⟩,fun x _ => shear_degree f v x d.p⟩

theorem eligible_translation (ad : AD M) (l a : N M) (s : 0 < width M m) (v : b = 0 ∨ b = 1) :
    eligible d (translation l a s v) :=
  ⟨translationCore d a _ b,translation_full d ad a b s v,
    fun x h => (translation_comparison d a b s x h).2.2.1⟩

end IU881.Freeze.Block
