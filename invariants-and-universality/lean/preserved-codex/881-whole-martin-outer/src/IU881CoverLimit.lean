import IU881StageWeight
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

variable {O : M.obj}

theorem weight_witness (g : BorelProbability M μ) (e : M.mem E (ActualBorel M))
    (p : 0 < amount M μ E) (k : N M) :
    ∃ x : Real M, M.mem x.v E ∧ 0 < weight M μ E (digit x k) := by
  have r (n : N M) : ∃ x : Real M, 0 < weight M μ E (Cyl x n) := by
    apply D.ind (r:=fun i => ∃ x : Real M, 0 < weight M μ E (Cyl x i)) _ _ _ n
    · apply D.exR
      exact (SV.const _).lt (weightV _ _ (cylD (RV.view (V.last _)) (Num.norm (V.root M)).up))
    · refine ⟨zeroTape M,?_⟩
      have t : inputCell M (Cyl (zeroTape M) 0) = IU882.C M := by
        apply M.ext; intro i
        rw [inputCell_eq,tapeCylinder_spec]
        exact ⟨And.left,fun u => ⟨u,fun j l => (lt0 _ l).elim⟩⟩
      have a : TapeMeet M (IU882.C M) E = E := M.ext _ _ (fun i => (tapeMeet_spec _ _ _).trans
        ⟨And.right,fun x => ⟨((actualBorel_spec _).mp e).1 _ x,x⟩⟩)
      rw [weight,marked,t,a]; exact p
    rintro i ⟨x,b⟩
    have a : Level i (Cyl x i) := ⟨x,rfl⟩
    rw [← weight_branch g e a 1,branch,branch,branch] at b
    obtain ⟨y,l⟩ := IU821FO.child a (Or.inl (rfl : (0:N M) = 0))
    obtain ⟨z,w⟩ := IU821FO.child a (Or.inr (rfl : (1:N M) = 1))
    rw [l,w] at b
    by_cases t : 0 < weight M μ E (Cyl y (S i))
    · exact ⟨y,t⟩
    exact ⟨z,by grind only⟩
  obtain ⟨x,h⟩ := r (digitDepth k)
  have q : ∃ i, M.mem i (marked M (digit x k) E) := by
    by_contra v
    have y := eqSub (show M.sub (marked M (digit x k) E) M.empty from
      fun _ w => (v ⟨_,w⟩).elim) (subNil _)
    unfold digit at y
    exact h.ne ( (mass_zero g (marked_borel _ e)).mpr (by rw [y,g.2.1]) ).symm
  obtain ⟨i,j⟩ := q
  rw [marked,tapeMeet_spec] at j
  obtain ⟨z,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp e).1 _ j.2)
  rw [inputCell_spec,view_eq] at j
  exact ⟨z,j.2,by unfold digit; rw [← cyl_eq (agreeCyl j.1.2)]; exact h⟩

theorem visible_limit (g : BorelProbability M μ) (h : M.mem E (ActualBorel M))
    (v : ∀ x : Real M, M.mem x.v E → ∃ i, hit M O x.v i)
    (w : 0 ≤ δ) (p : ∀ i, weight M μ (TapeMeet M E (visible O (n +ₘ i))) a ≤ δ) :
    weight M μ E a ≤ δ := by
  let Y := fun i : N M => marked M a (TapeMeet M E (visible O (n +ₘ i)))
  have f : wordTable M (ActualBorel M) Y := word_table (vTapeMeet (V.const _)
    (vTapeMeet (V.const _) (visibleV O ((Num.const n).add (Num.norm (V.root M))))))
    (fun _ => marked_borel _ (borel_meet h (visible_borel _ _)))
  have l : Increasing M (wordGraph M Y) := by
    intro i j t x
    rw [f.2,f.2]; simp only [Y,marked,tapeMeet_spec]
    exact fun e => ⟨e.1,e.2.1,visible_mono O (monoR n t) _ e.2.2⟩
  have b (x) : M.mem x (marked M a E) ↔ ∃ i : N M, M.mem x (IU823FO.read M (wordGraph M Y) i.v) := by
    rw [marked,tapeMeet_spec]
    constructor
    · rintro ⟨x₁,x₂⟩
      obtain ⟨z,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp h).1 _ x₂)
      obtain ⟨i,j⟩ := v z x₂
      refine ⟨i,?_⟩
      rw [f.2]; simp only [Y,marked,tapeMeet_spec]
      exact ⟨x₁,x₂,(visible_mem _ _ _).mpr ⟨i,leQ n i,j⟩⟩
    rintro ⟨i,w⟩
    rw [f.2] at w; simp only [Y,marked,tapeMeet_spec] at w
    exact ⟨w.1,w.2.1⟩
  have r := probability_continuity_below g _ _ f.1 (marked_borel a h) l b
  unfold weight amount
  rw [← from_order (cutVal_nonnegative _) w,cv_raw (marked_value g h a)]
  apply r.2.2 _ δ.pos.ok
  intro i
  have e := p i
  unfold weight amount at e
  rw [← from_order (cutVal_nonnegative _) w,cv_raw (marked_value g (borel_meet h (visible_borel _ _)) a)] at e
  rw [values_read,f.2]; exact e
end IU881.Freeze.Block.Fourier
