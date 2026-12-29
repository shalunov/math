import RR.ModelEdge
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

/-- Form one actual null code before applying the parameter theorem. -/
theorem small_union {E D : Real M} (h : Small D) (g : Small E) :
    ∃ B : Real M, Small B ∧ (∀ x, ¬AllOpen B x → ¬AllOpen D x) ∧
      (∀ x, ¬AllOpen B x → ¬AllOpen E x) := by
  let n := Num.norm (V.root M)
  obtain ⟨B,u⟩ := mark_set (fun k w => Mark D (S k) w ∨ Mark E (S k) w)
    ((markD (RV.const D) n.lo.s n.hi).or (markD (RV.const E) n.lo.s n.hi))
  refine ⟨B,(small_iff _).mpr ?_,?_,?_⟩
  · intro k m
    apply ll _ (plus_bound ((small_iff D).mp h (S k) m) ((small_iff E).mp g (S k) m))
    apply stretch_mono
    apply union_count (hit_count _ _ _) (hit_count _ _ _) (hit_count _ _ _)
      (hit_pred _ _ _) (hit_pred _ _ _)
    rintro _ ⟨x,rfl,w,l,a,b⟩
    exact ((u _ _).mp a).imp (fun c => ⟨x,rfl,w,l,c,b⟩) (fun c => ⟨x,rfl,w,l,c,b⟩)
  · intro a l v
    apply l
    intro i
    obtain ⟨w,r,t⟩ := v (S i)
    exact ⟨w,(u _ _).mpr (.inl r),t⟩
  · intro a l v
    apply l
    intro i
    obtain ⟨w,r,t⟩ := v (S i)
    exact ⟨w,(u _ _).mpr (.inr r),t⟩

theorem not_thin_univ (M : Model.{u}) : ¬Thin (M:=M) (fun _ => True) 1 := by
  rintro ⟨B,h,w⟩
  let j := Num.norm (V.root M)
  obtain ⟨U,r⟩ := mark_set (fun _ u => Mark B 1 u) (markD (RV.const _) (Num.const _) j.hi)
  have a : Cap U 1 1 := by
    intro m
    have t : Hit U 0 m = Hit B 1 m := by funext v; simp only [Hit,r]
    rw [charge,t]
    exact (bound_iff _ _).mp h m
  have p : (1 : N M) < pow 1 := by
    rw [pow,show (1 : N M) = S 0 from rfl,stretch_s,stretch_zero,ps,p0]
    exact next _
  obtain ⟨z,b⟩ := survivor p a
  obtain ⟨v,m,n⟩ := w z trivial
  exact b ⟨v,(r _ _).mpr m,n⟩

theorem positive_good {P : Real M → Prop} (h : Thin (fun x => ¬ P x) (S 1)) :
    Positive P := by
  refine ⟨S 1,fun e => not_thin_univ M ((h.either e).sub ?_)⟩
  exact fun x _ => or_iff_not_imp_left.mpr not_not.mp

/-- The selected representative, before the choice of transport family.
All exceptional sets are merged into a single shared code. -/
theorem select_common (ad : AD M) {F : Real M → M.obj} (f : DegreeMap F)
    {a : Real M → Real M} {D : Real M} (d : Field (fun t => (a t).v))
    (s : Small D) (v : ∀ x y, ¬AllOpen D x → ¬AllOpen D y → degree x = degree y →
      degree (a x) = degree (a y)) :
    ∃ (g : Real M → Real M) (C E : Real M), Field (fun x => (g x).v) ∧
      (∀ t, Reads C t (g t)) ∧ Small E ∧ (∀ x, ¬AllOpen E x → ¬AllOpen D x) ∧
      (∀ x, ¬AllOpen E x → F (a x) = degree (g x)) ∧
      (∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
        degree (g x) = degree (g y)) := by
  obtain ⟨g,C,U,w,q,l,z,b⟩ := slice_selection ad f d
  obtain ⟨E,r,i,j⟩ := small_union s l
  exact ⟨g,C,E,w,q,r,i,fun x h => z x (j x h),fun x y h t m =>
    b x y (j x h) (j y t) (v x y (i x h) (i y t) m)⟩

end RR.Internal
