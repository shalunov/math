import DenseDigits824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
namespace Brief824.Degree
open Classical
universe u
variable {M : Model.{u}} (h : ZF M.toSets)
variable {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {f : M.obj}

noncomputable def localDigits (f : M.obj) (k : N M) (a : Real M) (i : N M) : N M :=
  if Banned (chosenMask f k i) a then 1 else 0

theorem localDigitsD (f : M.obj) (k : N M) (b : RV A x) :
    FnV A (fun y => localDigits f k (x y)) :=
  Num.cond (bannedD (chosenMaskD f k (Num.norm (V.last A))) b.up) (Num.const _) (Num.const _)

theorem localDigits_iff (f : M.obj) (k : N M) (a : Real M) (i : N M) :
    bit (tape (localDigits f k a)) i = 1 ↔ Banned (chosenMask f k i) a := by
  have u := (localDigitsD (A:=base M) f k (RV.const a)).internal M.empty
  rw [u.bit_tape,localDigits]
  split
  · exact iff_of_true b1 ‹_›
  · exact iff_of_false (by rw [b0]; exact Ne.symm nz) ‹_›

include h

/-- At any internal precision, one family of finite lookups agrees
simultaneously with every output bit away from a single small open. -/
theorem Lusin_approx (z : Relative.choice M.toSets) (mf : codedMap M.toSets f) (k : N M) :
    ∃ U : M.obj, ∃ B : Real M → Real M, smallOpen M.toSets U k.v ∧
      (∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}, RV A x → RV A (fun t => B (x t))) ∧
      (∀ i : N M, ∃ n, Local n (fun a => bit (B a) i = 1)) ∧
      ∀ a : Real M, ¬openCover M.toSets U (binary a) → binary (B a) = M.app f (binary a) := by
  have dc := dc_of_choice (M:=M) z
  have u := chosenMask_good h dc mf k
  let F := fun i => maskError f i (chosenMask f k i)
  have d : ChoiceDef M F := fun i a => maskErrorD f i (chosenMaskD f k i) a
  obtain ⟨E,b,e⟩ := collect (dc_choice dc) d (k:=k) (fun i => (u i).2)
  obtain ⟨U,v,g⟩ := move_open_bound h b
  refine ⟨U,fun a => tape (localDigits f k a),v,fun a => (localDigitsD f k a).tape,?_,?_⟩
  · intro i
    obtain ⟨n,w⟩ := (u i).1
    exact ⟨n,fun a y j p => (localDigits_iff f k y i).mpr
      (w a y j ((localDigits_iff f k a i).mp p))⟩
  · intro a y
    have l : tape (localDigits f k a) = denseRead f a := by
      apply Real.by_mem
      intro i
      have t : bit (denseRead f a) i = 1 ↔ Banned (chosenMask f k i) a :=
        Classical.byContradiction fun o => y ((g a).mpr (e i a o))
      exact bit_one.symm.trans (((localDigits_iff f k a i).trans t.symm).trans bit_one)
    exact (congrArg binary l).trans (denseRead_correct h mf a)
end Brief824.Degree
