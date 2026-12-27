import K852Regular
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU852FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}

variable {G : M.obj} {b : N M} {f : Real M → N M}

/-- If a positive residual survived, a one-hot continuous readout
on a positive closed piece would split that piece into countably many
closed patches, each with a constant value. Each patch costs arbitrarily
little by minimality. The internal geometric sum rules this out. -/
theorem vanishing (ad : AD M) (d : Numeric M f)
    (g : ∀ i, Optimal (BoundedOff f) (plus b (S i)) (entry M G i)) (k : N M) :
    Thin (Residual M G) k := by
  apply Classical.byContradiction
  intro z
  obtain ⟨B,t,r⟩ := closed_inside ad z
  obtain ⟨R,u,e⟩ := one_hot d
  obtain ⟨W,l,⟨C,h⟩,a⟩ := positive_piece ad u t
  let m := S (exponent (S k) 0)
  let F := fun i x => ¬OpenAt W 0 x ∧ stage C (lo i) (hi i) x
  have df : ChoiceDef M F := fun v x => (openR W 0 x).neg.and
    (stageD (RV.const C) v.lo v.hi x)
  have small (i) : Thin (F i) (plus m (S i)) := by
    obtain ⟨V,w⟩ := solo_open (P:=fun x => OpenAt W 0 x ∨ ¬stage C (lo i) (hi i) x)
      (fun x => (openR W 0 x).or (stageR C _ _ x).neg)
      ((openO _ _).either (stageL _ _ _).neg.overt)
    have v : BoundedOff f V := by
      refine ⟨lo i,fun x no => ?_⟩
      obtain ⟨y,p,q⟩ := h x (fun c => no ((w x).mpr (.inl c)))
      have y1 : stage C (lo i) (hi i) x := not_not.mp (fun c => no ((w x).mpr (.inr c)))
      exact .inl ((e x y p _).mp ((q _).mpr (stage_open _ y1)))
    let j := plus m (S i)
    apply thin_lower (k:=plus b (S j)) _ (ll (le_of_lt (next _)) (leQ _ _))
    exact (small_loss (g j) v).sub fun x c =>
      ⟨r _ (a _ c.1) j,fun p => ((w _).mp p).elim c.1 (fun n => n c.2)⟩
  apply (large_iff _ _).mp l
  apply (thin_sum ad df small).sub
  intro x p
  obtain ⟨y,t,c⟩ := h x p
  obtain ⟨n,s⟩ := (covered _ _ _).mp ((c _).mp ((e x y t _).mpr rfl))
  refine ⟨cp (f x) n,p,?_⟩
  rwa [lo_cp,hi_cp]

/-- Continuity of upper tails for any internally defined integer
observable, even one presented without a Borel code. -/
theorem small_tail (ad : AD M) (d : Numeric M f) (k : N M) :
    ∃ m, Thin (fun x => m < f x) k := by
  let b := S k
  obtain ⟨B,v⟩ := all_open M
  obtain ⟨G,g⟩ := optimize (F:=fun _ => BoundedOff f) (r:=fun i => plus b (S i))
    ad (fun _ x => offD d x) (graph_exists ((Num.const _).add (Num.norm (V.root _)).s))
    (fun _ => ⟨B,0,fun x h => (h (v x)).elim⟩)
  let F := fun i x => Env M G i x ∧ ¬ Env M G (S i) x
  have df : ChoiceDef M F := fun i x => (envD G i x).and (envD G i.s x).neg
  have losses : Thin (fun x => ∃ i, F i x) b :=
    thin_sum ad df (fun i => small_loss (g i) (g (S i)).1)
  obtain ⟨m,p⟩ := (g 0).1
  refine ⟨m,((vanishing ad d g b).either losses).sub ?_⟩
  intro x high
  by_cases z : ∃ i, F i x
  · exact .inr z
  left
  intro i
  apply D.ind (r:=fun j => Env M G j x) _ _ _ i
  · exact envD G (Num.norm (V.root _)) (RV.const _)
  · exact not_not.mp (fun n => nlt (p x n) high)
  · exact fun j a => not_not.mp (fun n => z ⟨j,a,n⟩)
end IU852FO
