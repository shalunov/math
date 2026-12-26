import J821Hulls
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

def start (M : Model.{u}) : N M := cp 0 0
variable {s q : Fn M} {G : M.obj} {k : N M}

theorem root_covers (hs : Inside s) (g : Encloses s k (start M) (entry M G (start M))) :
    ∀ x, Projection s k x → Env M G (start M) x := by
  rintro _ ⟨q,d,e,rfl⟩
  obtain ⟨z,rfl⟩ := d.repr
  apply g z e
  rw [start,lo_cp,hi_cp]; exact iter_zero _ (stI hs d)

theorem retain {P : Real M → Prop} {b : N M} {E : Real M}
    (p : ¬Thin P b) (e : Bound E (S b)) (d : Region M (fun x => ¬P x))
    (o : Overt (fun x => ¬P x)) :
    ∃ W : Real M, Large W (S b) ∧ ∀ x, ¬OpenAt W 0 x → P x ∧ ¬OpenAt E (S b) x := by
  obtain ⟨W,w⟩ := solo_open (P:=fun x => ¬P x ∨ OpenAt E (S b) x)
    (fun v => (d v).or (openR _ _ v)) (o.either (openO _ _))
  refine ⟨W,(large_iff _ _).mpr ?_,fun x h =>
    ⟨not_not.mp (fun n => h ((w _).mpr (.inl n))),fun n => h ((w _).mpr (.inr n))⟩⟩
  intro h
  have t : Thin (OpenAt E (S b)) (S b) := ⟨E,e,fun _ => id⟩
  apply p
  apply (h.either t).sub
  intro x r
  by_cases v : OpenAt E (S b) x
  · exact .inr v
  exact .inl (fun l => ((w _).mp l).elim (fun a => a r) v)

theorem positive_core (ad : AD M) (hs : Inside s) (h : FiniteAvoidance s k) :
    ∃ G : M.obj, ∃ W : Real M, Large W (S (exponent k 0)) ∧
      ∀ x, ¬OpenAt W 0 x → Env M G (start M) x ∧ Pass s k G x := by
  let b := exponent k 0
  obtain ⟨G,g⟩ := optimize_env ad hs k (S (S b))
  obtain ⟨m,E,e,v⟩ := truncate_open (entry M G (start M)) (S (S b))
  let P := stage (entry M G (start M)) 0 m
  have a : Thin (OpenAt E (S (S b))) (S (S b)) := ⟨E,e,fun _ => id⟩
  obtain ⟨F,f,t⟩ := a.either (defect ad hs g)
  let Q := fun x => P x ∧ ¬OpenAt F (S b) x
  obtain ⟨W,w⟩ := solo_open (P:=fun x => ¬P x ∨ OpenAt F (S b) x)
    (fun r => (stageR _ _ _ r).neg.or (openR _ _ r))
    ((stageL _ _ _).neg.overt.either (openO _ _))
  refine ⟨G,W,(large_iff _ _).mpr ?_,fun x hx => ?_⟩
  · intro z
    have r : Thin (OpenAt F (S b)) (S b) := ⟨F,f,fun _ => id⟩
    have u : Thin (Projection s k) b := by
      apply (z.either r).sub
      intro x p
      by_cases l : OpenAt F (S b) x
      · exact .inr l
      have y := (v _ (root_covers hs (g _).1 x p)).resolve_right
        (fun c => l (t _ (.inl c)))
      exact .inl (fun c => ((w _).mp c).elim (fun n => n y) l)
    obtain ⟨U,d,j⟩ := u
    obtain ⟨x,p,q⟩ := projection_positive hs h U d
    exact q (j _ p)
  · have q : Q x := ⟨not_not.mp (fun n => hx ((w x).mpr (.inl n))),
      fun n => hx ((w x).mpr (.inr n))⟩
    exact ⟨stage_open _ q.1,not_not.mp (fun l => q.2 (t _ (.inr l)))⟩
end IU821FO
