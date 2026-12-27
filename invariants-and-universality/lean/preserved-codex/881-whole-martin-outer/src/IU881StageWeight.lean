import IU881Backwards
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

attribute [local instance] IU891.Timed.structureOf
open IU891.Timed.Budget (stage stage_mem stage_mono stage_bound stageV)
variable {O : M.obj}

def visible (O : M.obj) (n : N M) := IU862.Native.Bridge.pull M (stage O n)

theorem visible_mem (O : M.obj) (n : N M) (x : Real M) :
    M.mem x.v (visible O n) ↔ ∃ i, i ≤ n ∧ hit M O x.v i := by
  rw [visible,pull_real,stage_mem,decode_encode,and_iff_right ((bits_spec _).mpr (encode_binary _))]

theorem visibleV (O : M.obj) (u : Num A i) : V A (fun a => visible O (i a)) :=
  vPull (stageV O u)

theorem visible_mono (O : M.obj) (h : k ≤ n) : M.sub (visible O k) (visible O n) := by
  intro w e
  rw [visible,pull_spec] at e ⊢
  exact ⟨e.1,stage_mono O h _ e.2⟩

theorem hit_move (e : TapePrefix M n x z) (h : k ≤ n) (r : hit M O x.v k) : hit M O z.v k := by
  obtain ⟨a,u,v,t⟩ := r
  refine ⟨a,u,v,fun i w => Iff.trans ?_ (t i w)⟩
  let j : N M := ⟨i,nat_sub_omega k i w⟩
  have q := e j (tll (show j < k from w) h)
  change M.mem j.v z.v ↔ M.mem j.v x.v
  unfold bit at q
  by_cases y : M.mem j.v x.v <;> by_cases a : M.mem j.v z.v <;>
    simp [y,a,nz,Ne.symm nz] at q ⊢

theorem visible_local (O : M.obj) (n : N M) : TapeLocal M (visible O n) n := by
  intro x y g
  rw [visible_mem,visible_mem]
  exact ⟨fun ⟨i,t,r⟩ => ⟨i,t,hit_move g t r⟩,
    fun ⟨i,t,r⟩ => ⟨i,t,hit_move (fun _ v => (g _ v).symm) t r⟩⟩

theorem visible_borel (O : M.obj) (n : N M) : M.mem (visible O n) (ActualBorel M) :=
  clopen_is_borel ⟨fun _ u => ((pull_spec _ _).mp u).1,n,visible_local _ _⟩

theorem visible_bound (g : NativeFair M μ) (h : budget M O n) (i : N M) :
    amount M μ (visible O (n +ₘ i)) ≤ density n := by
  have b := stage_bound g.2 h i
  have p := visible_borel O (n +ₘ i)
  have a : ¬ cutHas (IU823FO.read M μ (visible O (n +ₘ i))) (dyQ n 0) :=
    fun t => b.2 ((lifted_strict_iff g b.1 _).mpr t)
  rw [← value_mesh]
  exact (cv_le ((raw_add g).unit p) ⟨mesh_mem n,mesh_unit n⟩).mpr
    (cut_le_of_not_has (g.1.1.2 _ p) a)

theorem weight_part (g : BorelProbability M μ) (u : M.mem U (ActualBorel M)) (a : N M) :
    weight M μ U a ≤ amount M μ U :=
  (cv_le (marked_value g u a) ⟨g.1.2 _ u,probability_cut_bounded g u⟩).mpr
    (probability_mono g (marked_borel _ u) u (fun _ v => ((tapeMeet_spec _ _ _).mp v).2))

theorem visible_control (ad : AD M) (h : M.mem E (ActualBorel M)) (s : safeOn d z k E)
    (p : M.mem x.v E) (g : budget M O n) (i : N M) :
    let r := weight M (atLaw d z) (TapeMeet M E (visible O (n +ₘ i))) (digit x k)
    r*r*density (digitDepth k) ≤ 2*density n := by
  have b := visible_borel O (n +ₘ i)
  have q := guard_root d ad h b s (visible_local _ _) x p
  let a := digit x k
  have t : room d z k x k = 2 := by unfold room; grind only
  have r := cv_unit (ev_unit (prefix_unit d ad a) z)
  have u : capital d z a ≤ 1 := r
  have c := mul_self_le_mul_self (show 0 ≤ capital d z a from cutVal_nonnegative _) u
  have y := mul_le_mul_of_nonneg_right c (weight_nonneg d.μ (visible O (n +ₘ i)) a)
  have w := (weight_part d.m.1 b a).trans (visible_bound d.m g i)
  unfold childBound at q
  dsimp only at q ⊢
  rw [t] at q
  exact q.trans (by unfold a at *; grind only)
end IU881.Freeze.Block.Fourier
