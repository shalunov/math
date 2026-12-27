import IU881MatchedFlip
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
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

variable {S₁ S₂ : Real M → Prop}

theorem pair_between (ad : AD M) (n j l : N M) (h : Level k a) (t : b = 0 ∨ b = 1)
    (p : BTest M S₁) (q : BTest M S₂) (u : M.mem L (NumberCuts M)) (v : M.mem R (NumberCuts M))
    (c : ∀ z, S₁ z → M.sub L (refinedBit d n a j b z) ∧ M.sub (refinedBit d n a j b z) R) :
    M.sub (CutMul M L (read M d.μ (pairSlice d n a j l S₁ S₂)))
      (read M d.μ (pairSlice d n (extend a b) j l S₁ S₂)) ∧
    M.sub (read M d.μ (pairSlice d n (extend a b) j l S₁ S₂))
      (CutMul M R (read M d.μ (pairSlice d n a j l S₁ S₂))) := by
  have g := rail_between ((refined_unit d ad n j h t).tape d) (fair_law d.m)
    (slice_borel d n a j l p q) u v (fun x e => c _ ((paired_slice_mem d n a j l p q x).mp e).2.1)
  unfold pairSlice at *
  rw [refined_test d ad n j h t (paired_name_test j l p q).borel] at g
  exact g

def lowRefined (n a j b : N M) (q : QPos M) (z : Real M) :=
  ¬ cutHas (refinedBit d n a j b z) q

def highRefined (n a j b : N M) (q : QPos M) (z : Real M) :=
  cutHas (refinedBit d n a j b z) q

theorem separated_slice_null (ad : AD M) (j l : N M) (x : Real M) (v : n < k)
    (t : b = 0 ∨ b = 1) {q r : QPos M} (s : QLt q r) (u : cutHas (CutOne M) r) :
    read M d.μ (pairSlice d n (Cyl x k) j l (lowRefined d n (Cyl x k) j b q)
      (highRefined d n (Cyl (orbitFlip n x) k) l b r)) = M.empty := by
  have h : Level k (Cyl x k) := ⟨x,rfl⟩
  have e : Level k (Cyl (orbitFlip n x) k) := ⟨orbitFlip n x,rfl⟩
  have a := refined_unit d ad n j h t
  have w := refined_unit d ad n l e t
  have p : BTest M (lowRefined d n (Cyl x k) j b q) := (a.r.has q).neg
  have g : BTest M (highRefined d n (Cyl (orbitFlip n x) k) l b r) := w.r.has r
  have y := (pair_between d ad n j l h t p g (numerical_zero M) (rationalCut_mem q)
    (fun z z' => ⟨subNil _,rational_not_mem (a.r.cut z) z'⟩)).2
  have z := (pair_between d ad n l j e t g p (rationalCut_mem r) (cutOne_mem M)
    (fun z z' => ⟨rational_cut_below_positive (w.r.cut z) z',w.b z⟩)).1
  rw [← slice_flip_mass d n _ _ j l p g (flip_word_iff n k x),
      ← slice_flip_mass d n _ _ j l p g (fun z => flip_child_iff x z v t)] at z
  have m := slice_borel d n (Cyl x k) j l p g
  have c := d.m.1.1.2 _ m
  have f := subChain z y
  rw [cutMul_comm (rationalCut_mem r) c,cutMul_comm (rationalCut_mem q) c] at f
  apply Classical.byContradiction
  intro ne
  have o := mass_cancel c ne ((fair_law d.m).2.2.1 _ m) (rationalCut_mem r) (rationalCut_mem q)
    (subChain (rat_mono s) (rational_cut_below_positive (cutOne_mem M) u)) f
  exact qLt_irrefl q ((rationalCut_has _ _).mp (o _ ((rationalCut_has _ _).mpr s)))

end IU881.Freeze
