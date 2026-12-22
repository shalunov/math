module
public import SurfaceSlope14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.SurfaceSigns
open SurfaceCount Product14
variable {I α : Type} {U : Set (α → ℂ)} {n r : ℕ}

/-- Fiberwise coordinate derivative, with external real parameters frozen. -/
def rootPart (q : Equation I n) (x : I → ℝ) (z : Space (n+1)) (j : Fin (n+1)) :=
  part (fun w => val q (x,w)) z j

private def line (q : Equation I n) (j : Fin (n+1)) (w : I ⊕ Fin (n+1) → ℝ) (t : ℝ) :=
  val q (w ∘ Sum.inl,Function.update (w ∘ Sum.inr) j t)

private theorem lineForm (q : Equation I n) (j : Fin (n+1)) : MapR false (line q j) := by
  intro α U w t y hw ht hy
  apply eq _ hy
  apply valExpr q (x := fun a => w a ∘ Sum.inl) (fun k => hw (.inl k))
  intro k
  by_cases h : k = j
  · subst k; simpa using ht
  simpa [Function.update_of_ne h] using hw (.inr k)

private theorem line_hasDeriv (q : Equation I n) (j : Fin (n+1)) (x : I → ℝ) (z : Space (n+1)) :
    HasDerivAt (line q j (Sum.elim x z)) (rootPart q x z j) (z j) := by
  let f := fun t : ℝ => Function.update z j t
  have hfun : HasDerivAt f (axis j) (z j) := by
    apply hasDerivAt_pi.mpr
    intro k
    by_cases h : k = j
    · subst k
      simpa [f,axis] using hasDerivAt_id' (z j)
    simpa [f,axis,Function.update_of_ne h,Pi.single_eq_of_ne h] using hasDerivAt_const (z j) (z k)
  have hz : f (z j) = z := Function.update_eq_self _ _
  have h := (val_analytic q x (f (z j))).differentiableAt.hasFDerivAt.comp_hasDerivAt (z j) hfun
  rw [hz] at h
  exact h

theorem partialGraph (q : Equation I n) (j : Fin (n+1))
    {x : α → I → ℝ} {z : α → Space (n+1)} {y : α → ℝ}
    (hx : V false U x) (hz : V false U z) (hy : T false U y) :
    Form false U (fun a => rootPart q (x a) (z a) j = y a) := by
  let w := fun a => Sum.elim (x a) (z a)
  have hw : V false U w := by
    rintro (i|k)
    · exact hx i
    exact hz k
  apply (deriv_test (lineForm q j) hw (hz j) hy).congr
  intro a
  exact ⟨fun h => (line_hasDeriv q j (x a) (z a)).unique h,fun e => e ▸ line_hasDeriv q j (x a) (z a)⟩

def sector (q : Equation I n) (j : Fin (n+1)) (x : I → ℝ) : Set (Space (n+1)) :=
  {z ∈ regular q x | ∀ k, |rootPart q x z k| ≤ |rootPart q x z j|}

theorem sector_format (q : Equation I n) (j : Fin (n+1)) : Format false (sector q j) := by
  let W := joint (parameters I) (vars (n+1))
  let X := (I → ℝ) × Space (n+1)
  have hx : V false W Prod.fst := fun i => .var (.inl ⟨_,⟨i,rfl⟩,rfl⟩)
  have hz : V false W Prod.snd := fun k => .var (.inr ⟨_,⟨k,rfl⟩,rfl⟩)
  refine (regularFormat q).conj (Form.all _ (fun k => ?_))
  let R := fun (a : X) (y v : ℝ) =>
    rootPart q a.1 a.2 k = y ∧ rootPart q a.1 a.2 j = v ∧ ¬v*v < y*y
  have hf : Form false W (fun a => ∃ y v, R a y v) := by
    apply ex
    apply ex
    let Y := w (fresh false W)
    let V' := fresh false (extra W 1)
    have hY : T false (extra (extra W 1) 1) (fun a => (Local.readV a.1.2 0)*(Local.readV a.1.2 0)) := by
      simpa [T,Complex.ofReal_mul] using Y.mul Y
    have hV : T false (extra (extra W 1) 1) (fun a => (Local.readV a.2 0)*(Local.readV a.2 0)) := by
      simpa [T,Complex.ofReal_mul] using V'.mul V'
    exact (partialGraph q k (wv (wv hx)) (wv (wv hz)) Y).conj
      ((partialGraph q j (wv (wv hx)) (wv (wv hz)) V').conj (lt hV hY).neg)
  apply hf.congr
  intro a
  simp only [R,not_lt]
  rw [← sq_le_sq, sq, sq]
  exact ⟨fun ⟨_,_,rfl,rfl,h⟩ => h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

theorem sector_cover (q : Equation I n) (x : I → ℝ) (z : Space (n+1)) (hz : z ∈ regular q x) :
    ∃ j, z ∈ sector q j x := by
  classical
  obtain ⟨j,_,hj⟩ := (Finset.univ : Finset (Fin (n+1))).exists_max_image
    (fun i => |rootPart q x z i|) Finset.univ_nonempty
  exact ⟨j,hz,fun k => hj k (Finset.mem_univ _)⟩

theorem sector_branches (q : Equation I n) (x : I → ℝ) (z : Space (n+1)) (j : Fin (n+1))
    (hz : z ∈ sector q j x) :
    let e := Equiv.swap (0 : Fin (n+1)) j
    ∃ g : Space n → ℝ, AnalyticAt ℝ g (baseAt e z) ∧ g (baseAt e z) = z (e 0) ∧
      (∀ᶠ v in 𝓝 (baseAt e z), val q (x,putL e (v,g v)) = 0) ∧
      (∀ᶠ w in 𝓝 (baseAt e z,z (e 0)), val q (x,putL e w) = 0 → g w.1 = w.2) ∧
      (∀ i, |part g (baseAt e z) i| ≤ 1) ∧
      ∀ᶠ v in 𝓝 (baseAt e z), ∀ i, |part g v i| < 2 := by
  let e := Equiv.swap (0 : Fin (n+1)) j
  have he : e 0 = j := Equiv.swap_apply_left _ _
  have hn : 0 < |rootPart q x z 0| := abs_pos.mpr (by
    rw [rootPart,first_part]; exact hz.1.2.2)
  have hp : rootPart q x z j ≠ 0 := abs_pos.mp (hn.trans_le (hz.2 0))
  exact pivot_branch (val_analytic q x z) hz.1.2.1 e (he.symm ▸ hp) (he.symm ▸ hz.2)

/-- A three-way semialgebraic decomposition, not an assumption on nondegeneracy:
every point in each piece already has the normalized implicit branch above. -/
def SectorGate (r : ℕ) := ∀ {I : Type} [Fintype I] (q : Equation I 2) (j : Fin 3),
  ∃ K B : ℕ, ∀ x, cover 2 r K B (sector q j x)

theorem sector_iff : ImplicitGate r ↔ SectorGate r := by
  constructor
  · intro h I inst q j
    obtain ⟨k,b,H⟩ := h q
    refine ⟨k,b,fun x => ?_⟩
    obtain ⟨f,hf,hc⟩ := H x
    exact ⟨f,hf,fun z hz => hc z hz.1⟩
  intro h I inst q
  classical
  choose k b H using h q
  obtain ⟨B,hB⟩ := Finite.bddAbove_range b
  refine ⟨Fintype.card (Σ j, Fin (k j)),B,fun x => ?_⟩
  apply gather (k := k) (fun j => sector q j x)
    (fun i => increase (H i x) (hB (mem_range_self i)))
  exact sector_cover q x

theorem surface_sector_iff (hr : 0 < r) : SurfaceAtlas false r ↔ SectorGate r :=
  (implicit_iff hr).trans sector_iff

end EAC.ResultI.Count.HP.Uniform.SurfaceSigns
end
