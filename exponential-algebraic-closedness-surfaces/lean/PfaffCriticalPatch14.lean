module
public import PfaffFrontierRank14
@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
open EAC.ResultI.Count.HP.Uniform
variable {I J L : Type} {d p m n N : ℕ}

abbrev labels (m n:ℕ) := Fin m ⊕ Fin n
abbrev minus (m n:ℕ) (j:Fin n) := Fin m ⊕ {k:Fin n // k≠j}
def dropRow (j:Fin n) : minus m n j → labels m n := Sum.map id Subtype.val

variable {Q:labels m n→TConstraint I d} (a:Patch I (labels m n) d N Q)
def Patch.fn (q:I→ℝ) {L:Type} (s:L→labels m n) := joint Q (a.map q) q s
def Patch.val (q:I→ℝ) (i:labels m n) (v:Space a.width):= ((Q i).instanceAt q).integral (a.map q v)
def Patch.row (q:I→ℝ) (i:labels m n) (x:Space a.width) := fderiv ℝ (a.val q i) x
def Patch.R (q:I→ℝ) (j:Fin n) (x:Space a.width) : Prop :=
    linearRank (fderiv ℝ (a.fn q (@id (labels m n))) x)=linearRank (fderiv ℝ (a.fn q (dropRow (m:=m) j)) x)

theorem Patch.eval_row (hn:0<N) (q:I→ℝ) {x} (hx:x∈a.dom q) {L:Type} [Fintype L]
    (s:L→labels m n) (v:Space a.width) (l:L):
    fderiv ℝ (a.fn q s) x v l = a.row q (s l) x v := by
  have sm:=joint_smooth Q (a.map q) q s (a.sm q x hx)
  have h:=fderiv_apply (sm.differentiableAt (by exact_mod_cast hn.ne')) l
  exact (congrArg (fun T:Space a.width→L[ℝ] ℝ => T v) h).symm

theorem Patch.ker_fn (hn:0<N) (q:I→ℝ) {x} (hx:x∈a.dom q) {L:Type} [Fintype L]
    (s:L→labels m n) (v:Space a.width) :
    v∈(fderiv ℝ (a.fn q s) x).ker ↔ ∀ l,a.row q (s l) x v=0 := by
  change (fderiv ℝ (a.fn q s) x v=0) ↔ _
  rw [funext_iff];exact forall_congr' fun l=>by rw [a.eval_row hn q hx];rfl

theorem Patch.redundant (hn:0<N) (q:I→ℝ) {x} (hx:x∈a.dom q) (j:Fin n) :
    a.R q j x ↔ (fderiv ℝ (a.fn q (dropRow (m:=m) j)) x).ker≤(a.row q (.inr j) x).ker := by
  let F:=fderiv ℝ (a.fn q (@id (labels m n))) x
  let O:=fderiv ℝ (a.fn q (dropRow (m:=m) j)) x
  have hf:=a.ker_fn hn q hx (@id (labels m n))
  have ho:=a.ker_fn hn q hx (dropRow (m:=m) j)
  have sub:F.ker≤O.ker:=by intro u hu;apply (ho u).mpr;intro i;exact (hf u).mp hu (dropRow j i)
  have one:=F.toLinearMap.finrank_range_add_finrank_ker
  have two:=O.toLinearMap.finrank_range_add_finrank_ker
  change Module.finrank ℝ F.range=Module.finrank ℝ O.range ↔ _
  constructor
  · intro rank
    have e:F.ker=O.ker:=Submodule.eq_of_le_of_finrank_le sub (by omega)
    intro u hu;exact (hf u).mp (e.symm ▸ hu) (.inr j)
  intro dep
  have eq:F.ker=O.ker:=le_antisymm sub (by
    intro u hu;apply (hf u).mpr
    intro i;cases i with
    | inl k=>exact (ho u).mp hu (.inl k)
    | inr k=>by_cases h:k=j
             · subst k;exact dep hu
             exact (ho u).mp hu (.inr ⟨k,h⟩))
  change Module.finrank ℝ F.range+Module.finrank ℝ F.ker=_ at one
  change Module.finrank ℝ O.range+Module.finrank ℝ O.ker=_ at two
  rw [eq] at one;omega

theorem Patch.same_R (hn:0<N) (q:I→ℝ) {x y} (hx:x∈a.dom q) (hy:y∈a.dom q) (j:Fin n) :
    a.R q j x ↔ a.R q j y := by
  unfold R fn
  rw [a.joint_rank_same hn q hx hy _,a.joint_rank_same hn q hx hy _]

theorem Patch.alt (hn:0<N) (q:I→ℝ) {x} (hx:x∈a.dom q) :
    Function.Surjective ((fderiv ℝ (a.fn q Sum.inr) x).comp
       (fderiv ℝ (a.fn q Sum.inl) x).ker.subtypeL) ∨ ∃j,a.R q j x := by
  classical
  apply or_iff_not_imp_left.mpr
  intro bad
  obtain ⟨j,h⟩:=missing_axis ((fderiv ℝ (a.fn q Sum.inr) x).comp
       (fderiv ℝ (a.fn q Sum.inl) x).ker.subtypeL).toLinearMap bad
  refine ⟨j,(a.redundant hn q hx j).mpr ?_⟩
  intro v hv
  have hv':=(a.ker_fn hn q hx (dropRow (m:=m) j) v).mp hv
  have hs: v∈(fderiv ℝ (a.fn q Sum.inl) x).ker:=(a.ker_fn hn q hx Sum.inl v).mpr fun i=>hv' (.inl i)
  change a.row q (.inr j) x v=0
  rw [←a.eval_row hn q hx Sum.inr v j]
  apply h ⟨v,hs⟩
  intro k hk;exact (a.eval_row hn q hx Sum.inr v k).trans (hv' (.inr ⟨k,hk⟩))

theorem Patch.local_constant (hn:0<N) (q:I→ℝ) {x} (hx:x∈a.dom q) (j:Fin n) (red:a.R q j x) :
    ∀ᶠ y in 𝓝 x,a.fn q (dropRow (m:=m) j) y=a.fn q (dropRow (m:=m) j) x→a.val q (.inr j) y=a.val q (.inr j) x := by
  obtain ⟨A⟩:=a.level hn q hx (dropRow (m:=m) j)
  apply constant_on_level A hn (joint_smooth _ _ _ _ (a.sm _ _ hx)) ((integral_smooth _ N).contDiffAt.comp x (a.sm _ _ hx))
  filter_upwards [(a.op q).mem_nhds hx] with y hy
  exact (a.redundant hn q hy j).mp ((a.same_R hn q hx hy j).mp red)

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
end
