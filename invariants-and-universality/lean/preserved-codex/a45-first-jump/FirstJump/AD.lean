import FirstJump.InternalSpec
import FirstJump.GenericInternal
import RR.ModelA43

open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace FirstJump.Internal
universe u
variable {M : Model.{u}} {F : Real M → M.obj}

theorem random_below_jump (a : AD M) (d : DC M) :
    OnCone (fun x : Real M => ∃ r, TLe r (jump x) ∧ MartinLof x r) := by
  obtain ⟨b,l⟩ := (RR.Internal.ad M a d _ (jump_map M)
    ⟨view M M.empty,fun x _ => ⟨jump x,rfl,le_jump x,jump_strict x⟩⟩).1
  refine ⟨b,fun x u => ?_⟩
  obtain ⟨y,r,e,k,m⟩ := l x u
  exact ⟨r,k.trans ((degree_eq _ _).mp e).2,m⟩

theorem jump_shared_cone (a : AD M) (d : DC M) (h : OnCone (AboveJump F)) :
    OnCone (Shared F) := by
  obtain ⟨b,hb⟩ := onCone_inter h (random_below_jump a d)
  refine ⟨b,fun x u => ?_⟩
  obtain ⟨⟨y,e,k⟩,r,l,m⟩ := hb x u
  exact ⟨y,r,e,m,l,l.trans k⟩

/-- Theorem 1 (i) implies (ii) for arbitrary maps. -/
theorem jump_shared (a : AD M) (d : DC M) (h : OnCone (AboveJump F)) :
    Cofinal (Shared F) := cone_cofinal (jump_shared_cone a d h)

theorem interval_cases (a : AD M) (d : DC M) (f : DegreeMap F) (p : OnCone (Interval F)) :
    OnCone (fun x => F x = degree x) ∨ OnCone (Shared F) := by
  have dom : OnCone (Above F) := by
    obtain ⟨b,k⟩ := p
    exact ⟨b,fun x t => by obtain ⟨y,e,l,_⟩ := k x t; exact ⟨y,e,l⟩⟩
  exact (dichotomy a f dom).imp_right fun g => share_in_interval p (RR.Internal.ad M a d F f g).1

open FirstJump.GenericInternal in
theorem prescribed_witness (a : AD M) (d : DC M)
    (h : OnCone (fun b => F b = degree (jump b))) :
    OnCone (fun b => ∀ y, F b = degree y →
      ∀ g, MeetsDense (jump y) g →
      ∃ r, MartinLof (join b g) r ∧
        (∀ v, F (join b g) = degree v → TLe r v) ∧
        ComputableApproximation (join y g) r (fun _ => r) ∧
        ∃ n, ∀ e, n ≤ e → ¬Coincides b (fun _ => r) e) := by
  obtain ⟨c,u⟩ := onCone_inter (onCone_inter h (random_below_jump a d)) (prescribed h)
  refine ⟨c,fun b l y t g k => ?_⟩
  obtain ⟨⟨e,r,v,m⟩,_⟩ := u (join b g) (l.trans (join_l _ _))
  exact ⟨r,m,fun w p => v.trans ((degree_eq _ _).mp (e.symm.trans p)).1,
    ((u b l).2 y t g k).2.2 _ e r m v⟩

end FirstJump.Internal
