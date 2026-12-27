import IU863LocalVote
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Vote
open Masking Prefix
variable {U a b r s : Real M} {n h k m l : N M}

theorem finite_loss (v : ¬Thin (Dies U k h) l) :
    ∃ n, ∀ m, n ≤ m → pow m < stretch (size (Error U k h n) m) l := by
  let R := fun w => ∀ a, InCyl a w → Error U k h (lo w) a
  let w := (Num.norm (V.root M)).hi
  let a := RV.view (V.last (base M))
  obtain ⟨B,t⟩ := mark_set (M:=M) (fun _ => R) (by
    apply allR
    exact (inCylD a w.up).imp (errorD _ _ _ w.up.lo a))
  apply Classical.byContradiction
  intro q
  apply v
  refine ⟨B,(bound_iff B l).mpr ?_,fun a d => ?_⟩
  · intro n
    obtain ⟨m,r⟩ := not_forall.mp (fun e => q ⟨n,e⟩)
    have z := not_imp.mp r
    obtain ⟨u,y⟩ := apart z.1
    have p : stretch (charge B l n) u ≤ size (Error U k h n) m := by
      change stretch (size (stage B l n) n) u ≤ _
      rw [← size_scale (stageR _ _ _) (stageL _ _ _),← y]
      apply size_mono (stageR _ _ _) (errorR _ _ _ _)
      rintro b ⟨w,l,d,f⟩
      exact error_mono l ((t _ _).mp d b f)
    have e := ll (stretch_mono l p) ((total _ _).resolve_right z.2)
    rw [y,pow,stretch_assoc,stretch_swap] at e
    exact cancel_stretch e
  obtain ⟨n,u⟩ := dies_iff.mp d
  obtain ⟨m,z⟩ := width U k h n
  let j := cp n (ev m)
  refine ⟨Cyl a j,(t _ _).mpr ?_,own _ _⟩
  intro b f
  unfold Cyl at *
  rw [lo_tab]
  exact error_mono (cpL _ _)
    (errorLocal z _ _ ((agreeCyl f).mono (cpR _ _)) u)

theorem Width.up (h' : Width U k h n m) (d : m ≤ l) : Width U k h n l :=
  fun _ _ _ _ p q => h' _ _ _ _ (p.mono d) (q.mono d)

theorem widthD (U : Real M) (k h : N M) (p : Num A i) (q : Num A j) :
    D A (fun t => Width U k h (i t) (j t)) := by
  unfold Width
  apply D.allR; apply D.allR; apply D.allR; apply D.allR
  apply D.imp; · jl
  apply D.imp; · jl
  exact (passD U k h p.up.up.up.up (RV.view (V.last A)).up.up.up
    (RV.view (V.last A.up)).up.up).imp
    (passD U k h p.up.up.up.up (RV.view (V.last _)).up (RV.view (V.last _)))

theorem width_all (U : Real M) (k h n : N M) :
    ∃ m, n ≤ ev m ∧ ∀ i, i ≤ n → Width U k h i (ev m) := by
  suffices ∃ m, ∀ i, i ≤ n → Width U k h i m by
    obtain ⟨m,t⟩ := this
    exact ⟨cp m n,ll (cpR _ _) (leP _ _),fun _ e =>
      (t _ e).up (ll (cpL _ _) (leP _ _))⟩
  apply D.ind (r:=fun n => ∃ m, ∀ i, i ≤ n → Width U k h i m) _ _ _ n
  · apply D.exN; apply D.allN; apply D.imp; · fg
    exact widthD _ _ _ (Num.norm (V.last _)) (Num.norm (V.last _)).up
  · obtain ⟨m,p⟩ := width U k h 0
    exact ⟨m,fun i e => (anti e (zle _)).symm ▸ p⟩
  rintro i ⟨m,u⟩
  obtain ⟨j,v⟩ := width U k h (S i)
  refine ⟨cp j m,fun l e => ?_⟩
  rcases e with rfl|d
  · exact v.up (cpL _ _)
  exact (u _ (ltS.mp d)).up (cpR _ _)

end Vote

end IU863.Labels
end
