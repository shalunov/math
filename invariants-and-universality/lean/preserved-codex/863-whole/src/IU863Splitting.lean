import IU863Families
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels.Walsh
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
variable {n m l : N M}
open Masking Vote


variable {C : Real M → Z M} {G : N M → Real M → Z M} {j k : N M}
def good (m : N M) (C : Real M → Z M) (j : N M) (s : Real M) :=
  oneAt (¬Tagged m s j) (C s)
def bad (m : N M) (C : Real M → Z M) (j : N M) (s : Real M) :=
  oneAt (Tagged m s j) (C s)
def projected (m : N M) (G : N M → Real M → Z M) (j : N M) :=
  synth m (roll j) (G j)
theorem goodD (m : N M) (d : ZR C) : Family (good m C) :=
  fun _ _ _ _ p q => oneD (tagD m q p).neg (d q)
theorem badD (m : N M) (d : ZR C) : Family (bad m C) :=
  fun _ _ _ _ p q => oneD (tagD m q p) (d q)
theorem goodL (e : Flat m C) (j : N M) : Flat m (good m C j) := by
  intro a b h; unfold good
  rw [e a b h,propext ⟨tag_move h j,tag_move (back h) j⟩]
theorem badL (e : Flat m C) (j : N M) : Flat m (bad m C j) := by
  intro a b h; unfold bad
  rw [e a b h,propext ⟨tag_move h j,tag_move (back h) j⟩]
theorem projectedD (m : N M) (d : Family G) : Family (projected m G) := by
  intro Γ A i x u v
  apply massD (F:=fun t s => G (i t) s * chi m s (roll (i t) (x t)))
  have a := sampleD m (Num.norm (V.last A))
  exact (d u.up a).mul (chiD (Num.const _) a (rollD u.up v.up))

theorem good_energy (d : ZR C) (m j : N M) :
    energy m (good m C j) ≤ energy m C := by
  have p := (goodD m d).atNat j
  apply massLe m (p.mul p) (d.mul d)
  intro s; unfold good oneAt; have h := square (C s); split <;> grind

theorem bad_energy (d : ZR C) (m n : N M) :
    sum n (fun j => energy m (bad m C j)) ≤ energy m C := by
  have p := badD m d
  unfold energy
  have t := p.mul p
  rw [← switch t n m]
  apply massLe _ (t.sum n) (d.mul d)
  intro s; unfold total
  by_cases h : ∃ j, j < n ∧ Tagged m s j
  · obtain ⟨j,g,u⟩ := h
    rw [sumSingle (t.atReal s) g (by
      intro k _ v; unfold bad; rw [one_no (fun w => v (tag_unique w u))]; grind)]
    unfold bad; rw [one_yes u]; grind
  rw [sumEq (t.atReal s) (ziC 0) (n:=n) (by
    intro k g; unfold bad; rw [one_no (fun w => h ⟨k,g,w⟩)]; grind),sumC]
  have := square (C s); grind

theorem cross_good (d : ZR C) (z : ∀ s, Empty m s → C s = 0)
    (a : Wires m l (Masking.up j) (roll j)) (b : Wires m l (Masking.up k) (roll k))
    (ne : j ≠ k) :
    mass l (fun r => projected m (good m C) j r * projected m (good m C) k r) = 0 := by
  unfold projected
  rw [pairing a b ((goodD m d).atNat _) ((goodD m d).atNat _)]
  rw [massEq m (G:=fun _ => 0) (by
    intro s
    by_cases g : Tagged m s j
    · unfold good; rw [one_no (not_not.mpr g)]; grind
    by_cases u : Empty m s
    · unfold good; rw [one_yes g,z _ u]; grind
    rw [massEq m (G:=fun _ => 0) (by
      intro t
      by_cases p : Tagged m t k
      · unfold good; rw [one_no (not_not.mpr p)]; grind
      by_cases v : Empty m t
      · unfold good; rw [one_yes p,z _ v]; grind
      rw [orthogonal b a (distinct_good (Ne.symm ne) v u p g)]; grind),massC]
    grind),massC]
  grind

theorem split_synth (m : N M) (d : ZR C) (j : N M) (a : Real M) :
    synth m (roll j) C a =
    projected m (good m C) j a + projected m (bad m C) j a := by
  have r : ZR (fun s => chi m s (roll j a)) := fun _ _ _ t => chiD (Num.const _) t (RV.const _)
  unfold projected synth
  rw [← massAdd _ (((goodD m d).atNat j).mul r) (((badD m d).atNat j).mul r)]
  apply massEq; intro s; unfold good bad oneAt; split <;> grind
end IU863.Labels.Walsh
end
