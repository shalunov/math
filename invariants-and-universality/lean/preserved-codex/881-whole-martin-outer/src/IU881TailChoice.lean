import IU881Align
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

variable {S₁ S₂ S₃ : N M → M.obj}

def allSettled (T U V : N M → M.obj) (x : Real M) :=
  settled d 0 2 T x ∧ settled d 0 4 U x ∧ settled d (width M 2) 4 V x

theorem common_settled (ad : AD M) (s : straightSystems d) :
    ∃ T U V, deterministic d 0 2 T ∧ deterministic d 0 4 U ∧ deterministic d 2 4 V ∧
      conullAt d (allSettled d T U V) ∧ eventualType T := by
  obtain ⟨T,U,V,t,u,v,E,e,w⟩ := s
  have a := settled_full d ad t.1 ⟨E,e,fun _ g => (w _ g).1⟩ (positiveWidth M 1)
  have b := settled_full d ad u.1 ⟨E,e,fun _ g => (w _ g).2.1⟩ (positiveWidth M 3)
  have c := settled_full d ad v.1 ⟨E,e,fun _ g => (w _ g).2.2⟩ (positiveWidth M 3)
  have q : conullAt d (allSettled d T U V) := conullAnd d a (conullAnd d b c)
  refine ⟨T,U,V,t,u,v,q,classified t.1 ?_⟩
  obtain ⟨G,g,y⟩ := q
  obtain ⟨x,h⟩ := BorelEvent d.m g.1 (by rw [amount,g.2,cv_one]; exact zero_lt_one)
  obtain ⟨i,j,k⟩ := y x h
  exact pair_types d ad i.2.2.2.2 j.2.2.2.2 k.2.2.2.2

def follows (x : Real M) (n : N M) := ∀ i, n ≤ i →
  Cyl x (start 0 2 (S i)) = predict d 2 (Cyl x (start 0 2 i)) (observes d x)

theorem followsD (h : RV A y) (v : Num A i) : D A (fun t => follows d (y t) (i t)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  exact (v.up.le j).imp ((cylD h.up (startV 0 2 j.s)).eq
    (predictV d 2 (cylD h.up (startV 0 2 j)) (observationV _ _ h.up)))

theorem follows_full (t : ∃ a, ∀ i, a ≤ i → isRevealed 2 S₁ i) (s : settled d 0 2 S₁ x) :
    ∃ n, follows d x n := by
  obtain ⟨a,v⟩ := t
  obtain ⟨b,j⟩ := s.2.2.2.1
  exact ⟨a +ₘ b,fun i q => j i (ll (leQ _ _) q) (v i (ll (leP _ _) q))⟩

theorem prefix_decode (p : follows d x n) (q : follows d z n)
    (s : observes d x = observes d z)
    (e : Cyl x (start 0 2 n) = Cyl z (start 0 2 n)) : x = z := by
  have g (i : N M) : n ≤ i → Cyl x (start 0 2 i) = Cyl z (start 0 2 i) := by
    apply D.ind (r:=fun j => n ≤ j → Cyl x (start 0 2 j) = Cyl z (start 0 2 j)) _ _ _ i
    · let j := Num.norm (V.root M)
      exact ((Num.const _).le j).imp ((cylD (RV.const _) (startV 0 2 j)).eq (cylD (RV.const _) (startV 0 2 j)))
    · rintro (rfl|h)
      · exact e
      exact (lt0 _ h).elim
    rintro j ih (rfl|h)
    · exact e
    rw [p j (ltS.mp h),q j (ltS.mp h),ih (ltS.mp h),s]
  apply Real.by_bit
  intro i
  have t : i < start 0 2 (n +ₘ S i) :=
    tll (next i) (ll (leQ _ _) (start_grows 0 (positiveWidth M 1) _))
  have w := congrArg (fun a => look a i) (g (n +ₘ S i) (leP _ _))
  simpa only [Cyl,look_tab (bitIn _) t] using w

def choiceSystems :=
  ∃ T U V, deterministic d 0 2 T ∧ deterministic d 0 4 U ∧ deterministic d 2 4 V ∧
    conullAt d (allSettled d T U V) ∧ eventualType T

theorem observation_tail_choice (ad : AD M) (e : obstructs p G B) :
    ∃! μ, ∃ h : NativeFair M μ, blockComparison (M:=M) ⟨G,B,μ,p,h,e⟩ ∧
      jointGap (M:=M) ⟨G,B,μ,p,h,e⟩ ∧ straightSystems (M:=M) ⟨G,B,μ,p,h,e⟩ ∧
      choiceSystems (M:=M) ⟨G,B,μ,p,h,e⟩ := by
  obtain ⟨μ,⟨h,b,y,s⟩,r⟩ := observation_straightening ad e
  exact ⟨μ,⟨h,b,y,s,common_settled _ ad s⟩,fun _ t =>
    r _ ⟨t.choose,t.choose_spec.1,t.choose_spec.2.1,t.choose_spec.2.2.1⟩⟩
end IU881.Freeze.Block.Fourier
