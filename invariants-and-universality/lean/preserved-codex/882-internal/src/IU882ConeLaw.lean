import IU882NoSmooth
import IU882Commute
open IU16410 IU823FO Classical
noncomputable section
namespace IU882
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

theorem martins_law (ad : AD M) : ∃ L, Ultra M (Deg M) L ∧ Martin M L := by
  let test := fun A => ∃ b : Real M, ∀ x, TLe b x → M.mem (degree x) A
  have d : D (base M) test := by
    unfold test
    apply D.exR; apply D.allR; iq
  apply makeUltra (Deg M) test d
  · exact ⟨blank M,fun _ _ => (deg_spec _).mpr ⟨_,rfl⟩⟩
  · rintro ⟨b,h⟩
    exact M.empty_spec _ (h b (TLe.refl b))
  · rintro A B T ⟨a,h⟩ ⟨b,k⟩ w
    exact ⟨join a b,fun x l => w _ (h x ((join_l _ _).trans l)) (k x ((join_r _ _).trans l))⟩
  · intro A
    let F := fun x => if M.mem x A then M.omega else M.empty
    have df : V (base M) F :=
      V.ite ((V.root M).mem (V.const _)) (V.const _) (V.const _)
    obtain ⟨G,_,e⟩ := realize (Deg M) (C M) F df (by
      intro x _
      apply (M.power_spec _ _).mpr
      unfold F
      split
      · exact fun _ => id
      · exact (blank M).sub)
    obtain ⟨b,h⟩ := predict_bits ad G
    have eq (x : Real M) : M.mem (0 : N M).v (read M G (degree x)) ↔ M.mem (degree x) A := by
      rw [e _ ((deg_spec _).mpr ⟨x,rfl⟩)]
      unfold F
      split
      next t => exact iff_of_true (N.ok _) t
      next t => exact iff_of_false (M.empty_spec _) t
    by_cases r : M.mem (degree b) A
    · exact .inl ⟨b,fun x l => (eq _).mp ((h _ l 0).mpr ((eq _).mpr r))⟩
    · exact .inr ⟨b,fun x l => (diff_spec _ _ _).mpr ⟨(deg_spec _).mpr ⟨_,rfl⟩,
        fun u => r ((eq _).mp ((h _ l 0).mp ((eq _).mpr u)))⟩⟩

/-- Code a continuous Cantor map by the open inverse images of bit tests.
Both the code and the graph live in this same model. -/
def Local (M : Model.{u}) (g : M.obj) :=
  ∀ x : Real M, ∀ i : N M, ∃ w, Cylinder w x ∧ ∀ y : Real M, Cylinder w y →
    (M.mem i.v (read M g x.v) ↔ M.mem i.v (read M g y.v))

theorem dCylinder {Γ : Type u} {A : Ctx M Γ} {w : Γ → N M} {x : Γ → Real M}
    (a : Num A w) (b : RV A x) : D A (fun t => Cylinder (w t) (x t)) := by
  apply D.allN
  have n := Num.norm (V.last A)
  exact (n.lt a.lo.up).imp ((b.up.bit.call n).eq (a.up.look n).bool)

theorem real_code {g : M.obj} (m : Maps M (C M) (C M) g) (c : Local M g) :
    ∃ code : Real M, Coded M g code := by
  let P := fun z => ∀ y : Real M, Cylinder (hi (asN M z)) y →
    M.mem (lo (asN M z)).v (read M g y.v)
  have d : D (base M) P := by
    apply D.allR
    have j := (Num.norm (V.root M)).up
    have y := RV.view (V.last (base M))
    exact (dCylinder j.hi y).imp (j.lo.v.mem ((V.const _).rd y.v))
  obtain ⟨A,h⟩ := sep M.omega d
  let code : Real M := ⟨A,fun _ a => ((h _).mp a).1⟩
  have k (i w : N M) : M.mem (cp i w).v code.v ↔ ∀ y : Real M, Cylinder w y →
      M.mem i.v (read M g y.v) := by
    change M.mem _ A ↔ _
    rw [h,and_iff_right (cp i w).ok]
    unfold P; rw [asN_v,lo_cp,hi_cp]
  refine ⟨code,m,fun x i => ⟨?_,?_⟩,c⟩
  · intro b
    obtain ⟨w,a,e⟩ := c x i
    exact ⟨w,(k i w).mpr (fun y l => (e y l).mp b),a⟩
  · rintro ⟨w,l,b⟩
    exact (k _ _).mp l x b
end IU882
