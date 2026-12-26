import IU221Shifts
open IU16410 IU823FO IU821FO IU222FO
noncomputable section
namespace IU221FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}
variable {I e a Y F H : M.obj}


def Screen (P : N M → Real M → Prop) :=
  ChoiceDef M P ∧ AntitoneR P ∧ ∀ n, Local n (P n)

variable {P : N M → Real M → Prop} {U : Real M} {b n : N M}

theorem Screen.region (d : Screen P) (n : N M) : Region M (P n) :=
  fun r => d.1 (Num.const n) r

/-- The finite tests and the open code have identical rejection sets at
each internal level. -/
theorem screen_code (d : Screen P) :
    ∃ U : Real M, ∀ n x, stage U 0 n x ↔ ¬P n x := by
  let T (_ : N M) (w : N M) := ∀ x : Real M, InCyl x w → ¬P (lo w) x
  let v := (Num.norm (V.root M)).hi
  let a := RV.view (V.last (base M))
  obtain ⟨U,h⟩ := mark_set T (allR ((inCylD a v.up).imp (d.1 v.up.lo a).neg))
  refine ⟨U,fun n x => ⟨?_,fun r => ?_⟩⟩
  · rintro ⟨w,l,m,c⟩ t
    exact (h _ _).mp m x c (d.2.1 _ _ l x t)
  · refine ⟨Cyl x n,by rw [Cyl,lo_tab]; exact refl _,(h _ _).mpr ?_,own _ _⟩
    intro y hy
    rw [Cyl,lo_tab]
    exact (d.2.2 _).neg x y (agreeCyl hy) r

theorem closedD (U : Real M) :
    Screen (fun n x => ¬stage U 0 n x) :=
  ⟨fun n x => (stageD (RV.const _) (Num.const _) n x).neg,
    fun _ _ e a t r => t (stage_mono e a r),fun _ => (stageL _ _ _).neg⟩

theorem closed_gt (h : Large U b) (n : N M) :
    pow n < stretch (size (fun x => ¬stage U 0 n x) n) b := by
  apply (total _ _).resolve_left
  intro t
  exact (large_iff _ _).mp h ((thin_of_size ((closedD U).region n)
    ((closedD U).2.2 n) t).sub (fun _ x y => x (stage_open _ y)))

theorem charge_lt (h : Bound U b) {P : Real M → Prop} (d : Region M P)
    (big : pow n < stretch (size P n) b) :
    ∃ x, P x ∧ ¬stage U b n x := by
  apply Classical.byContradiction
  intro ne
  have le : size P n ≤ charge U b n := size_mono d (stageR U b n) n
    (fun x a => not_not.mp fun e => ne ⟨x,a,e⟩)
  exact nlt (ll (stretch_mono b le) ((bound_iff _ _).mp h n)) big

theorem screen_large (d : Screen P) (h : ∀ n, pow n < stretch (size (P n) n) b) :
    ∃ U : Real M, Large U b ∧ ∀ x, ¬OpenAt U 0 x → ∀ n, P n x := by
  obtain ⟨U,e⟩ := screen_code d
  refine ⟨U,?_,fun x hx n => not_not.mp (fun r => hx (stage_open _ ((e _ _).mpr r)))⟩
  intro E he
  obtain ⟨x,hx⟩ := nested (P:=fun n x => P n x ∧ ¬stage E b n x)
    (fun i x => (d.1 i x).and (stageD (RV.const _) (Num.const _) i x).neg)
    (fun _ _ l x r => ⟨d.2.1 _ _ l _ r.1,fun v => r.2 (stage_mono l x v)⟩)
    (fun n x y g t => ⟨d.2.2 n x y g t.1,(stageL _ _ _).neg x y g t.2⟩)
    (fun n => charge_lt he (d.region n) (h n))
  exact ⟨x,fun a => ((covered _ _ _).mp a).elim (fun n t => (e n x).mp t (hx n).1),
    fun a => ((covered _ _ _).mp a).elim (fun n t => (hx n).2 t)⟩

theorem preserve_lower {P Q : Real M → Prop} (p : Region M P) (q : Region M Q)
    (l : Local n P) {m : N M} (le : n ≤ m) (sub : ∀ x, Q x → P x)
    (big : pow m < stretch (size Q m) b) :
    pow n < stretch (size P n) b := by
  apply (total _ _).resolve_left
  intro h
  apply nlt _ big
  apply ll (stretch_mono _ (size_mono q p m sub))
  obtain ⟨j,rfl⟩ := IU821FO.apart le
  rw [size_scale p l]
  exact scale_le h j

end IU221FO
