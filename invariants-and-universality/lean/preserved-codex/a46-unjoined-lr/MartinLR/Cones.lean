import MartinLR.Minimum
import RR.ModelA43
import FirstJump.StatementAudit

/-! Quantifiers over ordinary maps of degrees. Every output representative
appearing in a conclusion is local to one argument of the map. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal (Cofinal Above AboveJump Shared cone_cofinal cofinal_cone)
open FirstJump.Minima.Internal (RandomMinimum)
noncomputable section
namespace MartinLR
universe u
variable {M : Model.{u}} {x y m A B : Real M} {F : Real M → M.obj}
  {P Q : Real M → Prop} {H R : Real M → Real M → Prop}
set_option maxHeartbeats 1800000

theorem cone_map (p : OnCone P) (h : ∀ x, P x → Q x) : OnCone Q := by
  obtain ⟨b,g⟩ := p
  exact ⟨b, fun z l => h z (g z l)⟩

theorem often_map (p : Cofinal P) (h : ∀ x, P x → Q x) : Cofinal Q := by
  intro b
  obtain ⟨x,l,g⟩ := p b
  exact ⟨x,l,h x g⟩

theorem not_cofinal_iff : ¬Cofinal P ↔ OnCone (fun x => ¬P x) := by
  constructor
  · intro q
    obtain ⟨b,h⟩ := Classical.not_forall.mp q
    exact ⟨b,fun x l p => h ⟨x,l,p⟩⟩
  rintro ⟨b,h⟩ q
  obtain ⟨x,l,p⟩ := q b
  exact h x l p

theorem jump_failure (ad : AD M) (f : DegreeMap F) (neg : ¬OnCone (AboveJump F)) :
    OnCone (fun x => ¬AboveJump F x) :=
  not_cofinal_iff.mp fun p => neg ((FirstJump.StatementAudit.i_iff_often ad f).mpr p)

theorem strict_above (g : OnCone (Raises F)) : OnCone (Above F) := by
  apply cone_map g
  rintro x ⟨y,e,l,_⟩
  exact ⟨y,e,l⟩

theorem above_rep (h : Above F x) (e : F x = degree A) : TLe x A := by
  obtain ⟨y,d,t⟩ := h
  exact t.trans ((degree_eq _ _).mp (d.symm.trans e)).1

theorem bound_reps (f : DegreeMap F) :
    BoundedAt H F x ↔ ∃ B, H x B ∧ ∀ A, F x = degree A → LR A B := by
  constructor
  · rintro ⟨a,b,e,h,v⟩
    exact ⟨b,h,fun r d => v.lower ((degree_eq _ _).mp (d.symm.trans e)).1⟩
  rintro ⟨b,h,v⟩
  obtain ⟨a,e⟩ := f.2.1 x
  exact ⟨a,b,e,h,v a e⟩

theorem bound_cone (ad : AD M) (f : DegreeMap F)
    (d : ∀ {Γ : Type u} {C : Ctx M Γ} {s t : Γ → Real M},
       RV C s → RV C t → D C (fun v => H (s v) (t v)))
    (inv : ∀ x y b : Real M, degree x = degree y → H x b → H y b)
    (p : Cofinal (BoundedAt H F)) : OnCone (BoundedAt H F) := by
  refine cone_of_cofinal ad _ ?_ ?_ p
  · intro Γ C s a
    apply D.exR
    apply D.exR
    let u := (RV.view (V.last C)).up
    let v := RV.view (V.last C.up)
    exact ((f.1.graph a.up.up).eq (V.degree u)).and ((d a.up.up v).and (lrD u v))
  rintro x y e ⟨a,b,c,t,z⟩
  exact ⟨a,b,(f.2.2 _ _ e).symm.trans c,inv x y b e t,z⟩

theorem ranked_cone (ad : AD M) (f : DegreeMap F)
    (d : ∀ {Γ : Type u} {C : Ctx M Γ} {s t : Γ → Real M},
       RV C s → RV C t → D C (fun v => R (s v) (t v)))
    (inv : ∀ x y r : Real M, degree x = degree y → R x r → R y r)
    (p : Cofinal (RankedAt R F)) : OnCone (RankedAt R F) := by
  refine cone_of_cofinal ad _ ?_ ?_ p
  · intro Γ C s a
    apply D.exR
    apply D.exR
    let u := (RV.view (V.last C)).up
    let v := RV.view (V.last C.up)
    exact ((f.1.graph a.up.up).eq (V.degree u)).and
      ((D.TLe v u).and ((mlD a.up.up v).and (d a.up.up v)))
  rintro x y e ⟨a,r,c,l,t,z⟩
  exact ⟨a,r,(f.2.2 _ _ e).symm.trans c,l,
    random_down ((degree_eq _ _).mp e).2 t,inv x y r e z⟩

/-- Strict growth and A.4.3 supply one usable stream before any upper
oracle is named. In particular no LR hypothesis on a joined output occurs. -/
theorem streams (ad : AD M) (dc : DC M) (f : DegreeMap F) (g : OnCone (Raises F)) :
    OnCone (fun x => ∀ A, F x = degree A → TLe x A ∧ ∃ r,
      TLe r A ∧ MartinLof x r ∧ (Preserves F x → MartinLof (jump x) r) ∧
      ∀ B, LR A B → LR (join x r) B) := by
  apply cone_map (onCone_inter (strict_above g) (RR.Internal.ad M ad dc F f g).1)
  rintro x ⟨a,y,r,e,d,h⟩ A v
  have l := above_rep a v
  have u := d.trans ((degree_eq _ _).mp (e.symm.trans v)).1
  exact ⟨l,r,u,h,fun p => p.jump_random v l u h,fun _ t => t.lower (join_le l u)⟩

/-- A fixed first minimum suffices simultaneously for the whole output degree. -/
theorem common_cone (p : OnCone (AboveJump F)) :
    OnCone (fun x => ∃ m, Minimum x m ∧ MartinLof x m ∧ TLe m (jump x) ∧
        ∀ a, F x = degree a → TLe m a) := cone_map p fun _ => common_minimum

theorem common_cofinal (p : OnCone (AboveJump F)) : Cofinal (Shared F) := by
  apply often_map (cone_cofinal p)
  intro x h
  obtain ⟨m,_,r,l,g⟩ := common_minimum h
  obtain ⟨a,e,_⟩ := h
  exact ⟨a,m,e,r,l,g a e⟩

theorem minimum_criterion (ad : AD M) (f : DegreeMap F) (a : OnCone (Above F)) :
    OnCone (AboveJump F) ↔ Cofinal (fun x => ∃ y m, F x = degree y ∧ Minimum x m ∧ TLe m y) := by
  constructor
  · intro h
    apply often_map (cone_cofinal h)
    intro x p
    obtain ⟨m,t,_,_,g⟩ := common_minimum p
    obtain ⟨y,e,_⟩ := p
    exact ⟨y,m,e,t,g y e⟩
  intro p
  apply (FirstJump.StatementAudit.i_iff_often ad f).mpr
  apply often_map (cofinal_cone p a)
  rintro x ⟨⟨y,m,e,t,l⟩,u⟩
  exact ⟨y,e,t.mark.jump_le.trans (join_le (above_rep u e) l)⟩

end MartinLR
