import IU881TapeGenerator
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

theorem two_depths (i j : N M) : ∃ k : N M, i ≤ k ∧ j ≤ k :=
  (total i j).elim (fun h => ⟨j,h,.inl rfl⟩) (fun h => ⟨i,.inl rfl,.inr h⟩)

theorem lower_cell (h : n ≤ k) (g : Cyl x k = Cyl z k) : Cyl x n = Cyl z n :=
  cyl_eq (fun i h' => agreeCyl ((canonical_word (n:=k) ⟨x,rfl⟩ z).mpr g) i (tll h' h))

def tiny (M : Model.{u}) (μ X : M.obj) (n : N M) :=
  M.mem X (ActualBorel M) ∧ M.sub (IU823FO.read M μ X) (mesh n)
theorem tinyV (μ : M.obj) (h : V A f) (v : Num A i) : D A (fun t => tiny M μ (f t) (i t)) := by
  have w := vRationalCutRead (dyV v (Num.const 0))
  simp only [qRead_code] at w
  exact (h.mem (V.const _)).and (dSub ((V.const μ).rd h) w)

theorem tiny_empty (h : NativeFair M μ) (n : N M) : tiny M μ M.empty n :=
  ⟨borel_empty M,by rw [h.1.2.1]; exact subNil _⟩

theorem tiny_pair (h : NativeFair M μ) (p : tiny M μ X (S n)) (q : tiny M μ Y (S n)) :
    tiny M μ (TapeUnion M X Y) n := by
  refine ⟨borel_union_two p.1 q.1,?_⟩
  have b := borel_diff_two p.1 q.1
  have e : TapeUnion M X Y = TapeUnion M (ClopenDiff M X Y) Y := by
    apply M.ext; intro t; rw [tapeUnion_spec,tapeUnion_spec,clopenDiff_spec]; tauto
  rw [e,probability_add_two h.1 b q.1 (disjoint_diff X Y),← mesh_half]
  exact cut_add_mono (h.1.1.2 _ b) (h.1.1.2 _ q.1) (mesh_mem _) (mesh_mem _)
    (subChain (probability_mono h.1 b p.1 (fun _ g => ((clopenDiff_spec _ _ _).mp g).1)) p.2) q.2

def stable (M : Model.{u}) (μ X : M.obj) :=
  ∀ j : N M, ∃ B, tiny M μ B j ∧ ∃ n : N M, ∀ x z : Real M,
    ¬ M.mem x.v B → ¬ M.mem z.v B → Cyl x n = Cyl z n → (M.mem x.v X ↔ M.mem z.v X)

theorem stableD (μ : M.obj) (v : V A f) : D A (fun t => stable M μ (f t)) := by
  apply D.allN; apply D.ex
  apply D.and (tinyV μ (V.last _) (Num.norm (V.last A)).up)
  apply D.exN; apply D.allR; apply D.allR
  have x := (RV.view (V.last A.up.up.up)).up
  have y := RV.view (V.last A.up.up.up.up)
  have n := (Num.norm (V.last A.up.up)).up.up
  have b := (V.last A.up).up.up.up
  exact (x.v.mem b).neg.imp ((y.v.mem b).neg.imp (((cylD x n).eq (cylD y n)).imp
    ((x.v.mem v.up.up.up.up.up).iff (y.v.mem v.up.up.up.up.up))))

theorem stable_local (h : NativeFair M μ) (t : TapeLocal M X n) : stable M μ X :=
  fun j => ⟨_,tiny_empty h j,n,fun x z _ _ g => t x z
    (agreeCyl ((canonical_word (n:=n) ⟨x,rfl⟩ z).mpr g))⟩

theorem stable_union (h : NativeFair M μ) (p : stable M μ X) (q : stable M μ Y) :
    stable M μ (TapeUnion M X Y) := by
  intro j
  obtain ⟨B,b,i,f⟩ := p (S j)
  obtain ⟨C,c,l,g⟩ := q (S j)
  obtain ⟨n,u,v⟩ := two_depths i l
  refine ⟨_,tiny_pair h b c,n,fun x z hx hz e => ?_⟩
  rw [tapeUnion_spec,not_or] at hx hz
  rw [tapeUnion_spec,tapeUnion_spec,f x z hx.1 hz.1 (lower_cell u e),g x z hx.2 hz.2 (lower_cell v e)]

theorem stable_family (h : NativeFair M μ) (v : IU882.Maps M M.omega (ActualBorel M) F)
    (w : ∀ i : N M, stable M μ (IU823FO.read M F i.v)) : stable M μ (RosterUnion M F) := by
  have p (n : N M) : stable M μ (PrefixUnion M F n) := by
    apply D.ind (r:=fun i => stable M μ (PrefixUnion M F i))
      (stableD μ (vPrefixUnion (V.const F) (Num.norm (V.root M)))) _ _ n
    · rw [prefixUnion_zero]; exact stable_local h (clopen_empty M).2.choose_spec
    intro i ih
    have t := ((actualBorel_spec _).mp (v.2 _ i.ok)).1
    have e : PrefixUnion M F (S i) = TapeUnion M (PrefixUnion M F i) (IU823FO.read M F i.v) :=
      M.ext _ _ fun z => (prefixUnion_succ F i t z).trans (tapeUnion_spec _ _ _).symm
    rw [e]; exact stable_union h ih (w i)
  intro j
  obtain ⟨i,t⟩ := roster_tail_small h v (S j)
  obtain ⟨B,b,n,g⟩ := p i (S j)
  have s := (actualBorel_sigma M).2.2.2 _ v
  refine ⟨_,tiny_pair h b ⟨borel_diff_two s (prefixUnion_borel v i),t⟩,n,fun x z hx hz e => ?_⟩
  rw [tapeUnion_spec,not_or,clopenDiff_spec] at hx hz
  have r := g x z hx.1 hz.1 e
  have u := prefix_sub F i x.v
  have l := prefix_sub F i z.v
  tauto

theorem stable_borel (h : NativeFair M μ) (v : M.mem X (ActualBorel M)) :
    stable M μ X := by
  obtain ⟨D,g⟩ := sep (ActualBorel M) (stableD μ (V.root M))
  have a : ModelSigma M D := by
    refine ⟨fun _ b => (actualBorel_sigma M).1 _ ((g _).mp b).1,
      (g _).mpr ⟨(actualBorel_sigma M).2.1,stable_local h (clopen_full M).2.choose_spec⟩,?_,?_⟩
    · intro E e
      obtain ⟨r,t⟩ := (g _).mp e
      refine (g _).mpr ⟨(actualBorel_sigma M).2.2.1 _ r,fun j => ?_⟩
      obtain ⟨B,b,n,f⟩ := t j
      refine ⟨B,b,n,fun x z hx hz k => ?_⟩
      rw [clopenDiff_spec,clopenDiff_spec,f x z hx hz k,
        and_iff_right (show M.mem x.v (IU882.C M) from (M.power_spec _ _).mpr x.sub),
        and_iff_right (show M.mem z.v (IU882.C M) from (M.power_spec _ _).mpr z.sub)]
    intro F f
    have w : IU882.Maps M M.omega (ActualBorel M) F :=
      ⟨f.1,fun i y => ((g _).mp (f.2 i y)).1⟩
    exact (g _).mpr ⟨(actualBorel_sigma M).2.2.2 _ w,
      stable_family h w (fun i => ((g _).mp (f.2 _ i.ok)).2)⟩
  exact ((g _).mp ((actualBorel_cyl_iff _).mp v D a (fun n x =>
    (g _).mpr ⟨native_borel_cylinder n x,stable_local h (tapeCylinder_clopen n x).2.choose_spec⟩))).2
end IU881.Freeze.Block.Fourier
