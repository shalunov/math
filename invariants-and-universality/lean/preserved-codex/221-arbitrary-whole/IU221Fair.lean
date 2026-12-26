import IU221Filler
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


theorem linkD (I e a F : M.obj) (n : N M) (y : Real M) :
    Region M (Link I e a F n y) :=
  fun v => (cellD v I e a F).eq (cellD (blendD (Num.const n) v (RV.const y)) I e a F)

theorem fair_link (ad : AD M) (p : Partition M Y) (f : Into M I Y F) (e a : M.obj) :
    ∃ n y, ConullOn (Link I e a F n y) := by
  obtain ⟨W,C,b,h,d⟩ := positive_lists ad p f e a
  obtain ⟨i,q,k,l⟩ := uniform_lower ad (I:=I) (e:=e) (a:=a) (F:=F) (C:=C) d h
  obtain ⟨y,U,u,v⟩ := fixed_filler ad (W:=W) (C:=C) (n:=i) (p:=q) (b:=k) l
  refine ⟨lo q,y,conull_of_thin ad (linkD I e a F (lo q) y) (saturation_thin ad u ?_ ?_)⟩
  · intro x hx
    have r := comparison p f (C:=C) (W:=W) (e:=e) (a:=a) d (v x hx)
    exact r.trans (unchanged I e a F (blend_tail (lo q) (add_tail x (unword q) (lo q)) y))
  · exact fun _ _ t c => link_tail t c

theorem fair_head (ad : AD M) (h : Numbered M I e) (a : M.obj)
    (p : Partition M Y) (f : Into M I Y F) :
    Factors I e a Y F ConullOn := by
  apply descend h f _ (fair_link ad p f e a)
  rintro P Q ⟨V,d,u⟩ k
  exact ⟨V,d,fun x hx => k x (u _ hx)⟩

/-- The head map receives only the subgraph on H of the degree input. -/
def retain (M : Model.{u}) (H t : M.obj) := array M H (read M t)

theorem retain_eq (s : M.sub H I) (a r : M.obj) :
    retain M H (draw M I a r) = draw M H a r := by
  apply array_eq (array_spec (I:=H) (f:=read M (draw M I a r)) (by fo)) (drawn _ _ _ _)
  exact fun z h => array_read (drawn _ _ _ _) (s _ h)

theorem restrict_degrees (s : M.sub H I) (a e : M.obj) (x : Real M) :
    retain M H (degrees I e a x) = degrees H e a x := by
  unfold degrees
  rw [retain_eq s]
  apply draw_congr
  intro z t
  rw [sample_at (s _ t),sample_at t]

theorem paired_heads (M : Model.{u}) (ad : AD M) (I e : M.obj) (h : Numbered M I e)
    (a Y F : M.obj) (_a : IU222FO.Rows M I a) (p : Partition M Y) (f : Into M I Y F) :
    Factors I e a Y F ConullOn ∧ Factors I e a Y F ResidualOn :=
  ⟨fair_head ad h a p f,category_head ad h a p f⟩

end IU221FO
