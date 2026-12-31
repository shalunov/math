import MartinLR.Cones

/-! The family of all one-row random minima is unchanged on replacing
an oracle by an equivalent one. This lets the proof use a cofinal family of
bounds directly without uniformizing the witnessing orders or representatives. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal (Cofinal Above AboveJump cofinal_cone)
open FirstJump.Minima.Internal (RandomMinimum universal)
noncomputable section
namespace MartinLR
universe u
variable {M : Model.{u}} {x y m A B : Real M} {F : Real M → M.obj}
  {H : Real M → Real M → Prop}
set_option maxHeartbeats 1800000

theorem mark_iff : RandomMinimum x m ↔ MartinLof x m ∧
    ∃ U, TLe U x ∧ FirstJump.Internal.Shifted.Minimum (fun v => ¬OpenAt U 0 v) m := by
  constructor
  · rintro ⟨r,K,⟨U,d,k⟩,h,g⟩
    exact ⟨r,U,d,(k _).mp h,fun v z => g v ((k v).mpr z)⟩
  rintro ⟨r,U,d,h⟩
  exact ⟨r,_,⟨U,d,fun _ => Iff.rfl⟩,h⟩

theorem mark_change (e : degree x = degree y) (p : RandomMinimum x m) : RandomMinimum y m := by
  obtain ⟨r,k,⟨U,d,v⟩,t⟩ := p
  obtain ⟨l,u⟩ := (degree_eq x y).mp e
  exact ⟨random_down u r,k,⟨U,d.trans l,v⟩,t⟩

theorem markD {Γ : Type u} {C : Ctx M Γ} {s t : Γ → Real M}
    (a : RV C s) (b : RV C t) : D C (fun v => RandomMinimum (s v) (t v)) := by
  simp only [mark_iff]
  apply D.and (mlD a b)
  apply D.exR
  let c := RV.view (V.last C)
  apply D.and (D.TLe c a.up)
  exact FirstJump.Internal.Shifted.minimumD (U:=fun z r => ¬OpenAt (view M z.2) 0 r)
    b.up (openD c (Num.const 0) b.up).neg
    (openD c.up (Num.const 0) (RV.view (V.last C.up))).neg

def PreservesMarks (F : Real M → M.obj) (x : Real M) :=
  ∀ A, F x = degree A → ∀ m, RandomMinimum x m → MartinLof A m

theorem PreservesMarks.fixed (p : PreservesMarks F x) : Preserves F x :=
  fun a e u v => p a e u v.mark

theorem marks_cone (ad : AD M) (f : DegreeMap F)
    (p : Cofinal (PreservesMarks F)) : OnCone (PreservesMarks F) := by
  refine cone_of_cofinal ad _ ?_ ?_ p
  · intro Γ C s a
    apply allR
    let r := RV.view (V.last C)
    apply D.imp ((f.1.graph a.up).eq (V.degree r))
    apply allR
    let m := RV.view (V.last C.up)
    exact (markD a.up.up m).imp (mlD r.up m)
  intro x y e t A v m r
  exact t A ((f.2.2 _ _ e).trans v) m (mark_change e.symm r)

/-- The universal test of the entire lower output captures a one-row mark. -/
def CaptureAt (H : Real M → Real M → Prop) (F : Real M → M.obj) (x : Real M) :=
  ∃ A B m, F x = degree A ∧ TLe x A ∧ ¬TLe (jump x) A ∧ H x B ∧
    LR A B ∧ RandomMinimum x m ∧ ∀ n, OpenAt (Joint.test A) n m

theorem capture_or_preserve (ad : AD M) (f : DegreeMap F)
    (a : OnCone (Above F)) (neg : ¬OnCone (AboveJump F)) (b : Cofinal (BoundedAt H F)) :
    Cofinal (CaptureAt H F) ∨ OnCone (PreservesMarks F) := by
  by_cases p : Cofinal (PreservesMarks F)
  · exact Or.inr (marks_cone ad f p)
  apply Or.inl
  apply often_map (cofinal_cone b (onCone_inter (not_cofinal_iff.mp p)
    (onCone_inter a (jump_failure ad f neg))))
  rintro x ⟨v,n,h,w⟩
  obtain ⟨B,c,L⟩ := (bound_reps f).mp v
  obtain ⟨A,z⟩ := Classical.not_forall.mp n
  obtain ⟨e,k⟩ := Classical.not_imp.mp z
  obtain ⟨m,t⟩ := Classical.not_forall.mp k
  obtain ⟨r,d⟩ := Classical.not_imp.mp t
  exact ⟨A,B,m,e,above_rep h e,fun u => w ⟨A,e,u⟩,c,L A e,r,
    Classical.byContradiction (fun s => d (((universal A).2.2.2 m).mpr s))⟩

end MartinLR
