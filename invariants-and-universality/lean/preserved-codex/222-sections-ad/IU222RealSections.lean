import IU222Mix
/- Fubini for internal tapes. Forward, bound the increasing open tests for
sections whose cost exceeds a fixed dyadic threshold. Backward, pass to a
positive closed subset via AD. Its decreasing large-section tests have a
positive closed intersection by internal compactness. Each surviving section
is itself positive. The argument uses the model's own natural numbers. -/
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Dyadic
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}
variable {I J U e : M.obj}

variable {D₀ : N M → Prop} {P : Real M → Prop} {F : N M → Real M → Prop}

theorem section_def (d : LocalPred M D₀) (p : Region M P) :
    Region M (fun x => Vanishes (fun y => P (mix D₀ x y))) := by
  intro Γ A x a
  apply D.allN; apply D.exR
  let c := RV.view (V.last A.up)
  let b := Num.norm (V.last A)
  apply D.and (boundD c b.up)
  apply allR
  let y := RV.view (V.last A.up.up)
  exact (p (mixD d a.up.up.up y)).imp (openD c.up b.up.up y)

theorem increasing_thin (d : ChoiceDef M F) (l : ∀ n, Local n (F n))
    (m : ∀ i j, i ≤ j → ∀ x, F i x → F j x) (k : N M)
    (c : ∀ n, stretch (size (F n) n) k ≤ pow n) :
    Thin (fun x => ∃ n, F n x) k := by
  obtain ⟨V,v⟩ := screen_code (P:=fun i x => ¬F i x)
    ⟨fun i x => (d i x).neg,fun i j t x a p => a (m i j t x p),fun n => (l n).neg⟩
  obtain ⟨E,e⟩ := mark_set (fun _ w => Mark V 0 w)
    (markD (RV.const V) (Num.const _) (Num.norm (IU823FO.V.root M)).hi)
  have eq (n x) : stage E k n x ↔ F n x := by
    have a := v n x
    simp only [not_not] at a
    rw [← a]
    simp only [stage,e]
  refine ⟨E,(bound_iff _ _).mpr ?_,fun x ⟨n,h⟩ => stage_open _ ((eq n x).mpr h)⟩
  intro n
  change stretch (size (stage E k n) n) k ≤ _
  rw [show stage E k n = F n from funext fun x => propext (eq n x)]
  exact c n

theorem forward (ad : AD M) (d : LocalPred M D₀) (p : Region M P)
    (h : Vanishes P) :
    Vanishes (fun x => ¬Vanishes (fun y => P (mix D₀ x y))) := by
  let F := fun b x => ¬ Thin (fun y => P (mix D₀ x y)) b
  have f : ChoiceDef M F := by
    intro Γ A i x a t
    apply D.neg; apply D.exR
    let v := RV.view (V.last A)
    apply D.and (boundD v a.up)
    apply allR
    let y := RV.view (V.last A.up)
    exact (p (mixD d t.up.up y)).imp (openD v.up a.up.up y)
  intro k
  apply Thin.sub (Q:=fun x => ¬Vanishes (fun y => P (mix D₀ x y)))
    (P:=fun x => ∃ b, F b x) _ (fun _ v => not_forall.mp v)
  apply thin_sum ad f
  intro b
  let l := plus k (S b)
  let j := plus l b
  obtain ⟨E,e,u⟩ := h j
  let T := fun n => thick D₀ (stage E j n) b n
  have t : ChoiceDef M T := thickD (F:=stage E j) d
    (fun n x => stageD (RV.const _) (Num.const _) n x) b
  have loc (n) : Local n (T n) := thickL d (stageL _ _ _) _
  have grow (n m) (le : n ≤ m) (x) (v : T n x) : T m x := by
    obtain ⟨r,rfl⟩ := IU821FO.apart le
    let Q := fun n y => stage E j n (mix D₀ x y)
    have a (n) : Region M (Q n) := fun y => stageR _ _ _ (mixD d (RV.const _) y)
    have g : Local n (Q n) := fun _ _ s => stageL _ _ _ _ _ (mix_move d (fun _ _ => rfl) s)
    have z := stretch_lt r v
    rw [stretch_swap (size _ _),← size_scale (a n) g,pow,← stretch_assoc] at z
    exact tll z (stretch_mono _ (size_mono (a n) (a _) _ (fun _ => stage_mono le _)))
  have bnd (n) : stretch (size (T n) n) l ≤ pow n :=
    forward_count ad d (stageR _ _ _) (stageL _ _ _) ((bound_iff _ _).mp e n)
  apply (increasing_thin t loc grow _ bnd).sub
  intro x v
  apply byContradiction; intro no
  apply v
  let Q := fun n y => stage E j n (mix D₀ x y)
  apply (increasing_thin (F:=Q)
    (fun n y => stageD (RV.const _) (Num.const _) n (mixD d (RV.const _) y))
    (fun _ _ _ a => stageL _ _ _ _ _ (mix_move d (fun _ _ => rfl) a))
    (fun _ _ le _ => stage_mono le _) b
    (fun n => (total _ _).resolve_right (fun g => no ⟨n,g⟩))).sub
  exact fun _ a => (covered _ _ _).mp (u _ a)

theorem backward (ad : AD M) (d : LocalPred M D₀) (p : Region M P)
    (h : Vanishes (fun x => ¬Vanishes (fun y => P (mix D₀ x y)))) :
    Vanishes P := by
  apply byContradiction; intro no
  obtain ⟨W,b,w,q⟩ := inner ad p no
  let F := fun n x => ¬ stage W 0 n x
  have f : Screen F := closedD _
  let T := fun n => thick D₀ (F n) (S b) n
  have sec (x) : Screen (fun n y => F n (mix D₀ x y)) :=
    ⟨fun n y => f.1 n (mixD d (RV.const _) y),fun _ _ l _ => f.2.1 _ _ l _,
      fun _ _ _ a => f.2.2 _ _ _ (mix_move d (fun _ _ => rfl) a)⟩
  have t : Screen T := by
    refine ⟨thickD d f.1 _,?_,fun n => thickL d (f.2.2 n) _⟩
    intro i j l x z
    have a := sec x
    exact preserve_lower (a.region i) (a.region j) (a.2.2 i) l (a.2.1 i j l) z
  obtain ⟨V,v,u⟩ := screen_large (b:=S b) t
    (fun n => backward_count ad d (f.region n) (f.2.2 _) (closed_gt w n))
  apply (large_iff _ _).mp v
  apply (h _).sub
  intro x a s
  obtain ⟨B,r,g⟩ := screen_large (b:=S b) (sec x) (u x a)
  apply (large_iff _ _).mp r
  exact (s _).sub fun y z => q _ (fun l =>
    ((covered _ _ _).mp l).elim fun n m => g y z n m)

theorem real_sections (ad : AD M) (d : LocalPred M D₀) (p : Region M P) :
    Vanishes P ↔ Vanishes (fun x => ¬Vanishes (fun y => P (mix D₀ x y))) :=
  ⟨forward ad d p,backward ad d p⟩

end IU222FO.Dyadic
