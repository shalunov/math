import IU8113Packed

open IU16410 IU823FO IU821FO IU8111 Classical
noncomputable section
namespace IU8113
universe u
variable {M : Model.{u}} {F I : M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000


theorem prefix_union (U E : Real M) (j : N M)
    (h : ∀ x, ¬OpenAt U 0 x → OpenAt E j x) :
    ∃ n, pow n ≤ plus (charge U 0 n) (charge E j n) := by
  let v := (Num.norm (V.root M)).hi
  obtain ⟨Q,q⟩ := mark_set (fun _ w => Mark U 0 w ∨ Mark E j w)
    ((markD (RV.const _) (Num.const _) v).or (markD (RV.const _) (Num.const _) v))
  obtain ⟨B,b⟩ := mark_set (M:=M) (fun _ w => w = w) (v.eq v)
  have allQ (x : Real M) : OpenAt Q 0 x := by
    by_cases g : OpenAt U 0 x
    · obtain ⟨w,e,t⟩ := g
      exact ⟨w,(q _ _).mpr (.inl e),t⟩
    obtain ⟨w,e,t⟩ := h _ g
    exact ⟨w,(q _ _).mpr (.inr e),t⟩
  obtain ⟨n,t⟩ := finite_cover (U:=B) (V:=Q) (m:=0) (fun x _ => allQ x)
  refine ⟨n,union_count (level_count n) (hit_count _ _ _) (hit_count _ _ _)
    (hit_pred _ _ _) (hit_pred _ _ _) ?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨w,l,m,p⟩ := t x ⟨Cyl x 0,by rw [Cyl,lo_tab]; exact refl _,(b _ _).mpr rfl,own _ _⟩
  rcases (q _ _).mp m with e|e
  · exact .inl ⟨x,rfl,w,l,e,p⟩
  · exact .inr ⟨x,rfl,w,l,e,p⟩

theorem positive_large {U : Real M} (h : PositiveClosed U) : ∃ j, Large U j := by
  obtain ⟨k,a,p,c⟩ := h
  refine ⟨S k,fun E t => ?_⟩
  apply byContradiction
  intro g
  obtain ⟨n,e⟩ := prefix_union U E (S k) (fun x y => not_not.mp (fun w => g ⟨x,y,w⟩))
  have v := stretch_mono (S k) e
  rw [stretch_add,scaled_pow] at v
  have z := ll v (sum_mono (refine_cap c n) ((bound_iff _ _).mp t n))
  change stretch (pow (S k)) n ≤ plus (stretch (ev a) n) (stretch 1 n) at z
  rw [← stretch_add,show (1 : N M) = S 0 from rfl,ps,p0] at z
  exact nlt (cancel_stretch z) (by rw [pow,stretch_s]; exact evlt p)

theorem positive_not_fair {U : Real M} (h : PositiveClosed U) : ¬ Fair (OpenAt U 0) := by
  intro f
  obtain ⟨j,e⟩ := positive_large h
  obtain ⟨E,b,r⟩ := fair_to_prefix f j
  obtain ⟨x,y,z⟩ := e E b
  exact z (r _ y)

theorem images_unit (hf : IU882.Maps M (IU882.Deg M) (IU882.Deg M) F)
    (i : IncidenceOf M F I) (h : FullImages M F) : ¬ Delta M I 0 1 := by
  rintro ⟨k,a,p,c,U,u,q⟩
  rw [zp] at q
  apply positive_not_fair (U:=U) ⟨k,a,p,q⟩
  apply (full_on_base hf h c).mono
  rintro r ⟨x,t,e⟩
  exact u x t r ((incidence_read hf i x r).mpr
    ((member_degree (hf.2 _ ((IU882.deg_spec _).mpr ⟨x,rfl⟩)) _).mpr e))

theorem images_to_moving (ad : AD M) (hf : IU882.Maps M (IU882.Deg M) (IU882.Deg M) F)
    (h : FullImages M F) : MovingHits M F := by
  obtain ⟨I,i,_,_,_,_,e⟩ := graph_unit_cut ad hf
  exact e.mp (images_unit hf i h)

end IU8113
