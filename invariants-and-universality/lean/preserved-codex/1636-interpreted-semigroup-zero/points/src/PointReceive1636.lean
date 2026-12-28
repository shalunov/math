import PointFamily1636

/-! Uniform choice of each host at an ordinal index. Existence of a
receiving host is read locally even for nonconstant internal indices. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}
  {p q : A} {H I X G J F : Name A}

theorem choose_row (i : Name A) (h : ∀ V : Ultra A, V.holds p → SemiFamily (obj V I) (obj V H))
    (hi : ∀ V : Ultra A, obj V i ∈ obj V I) :
    ∃ x g j : Name A, ∀ V : Ultra A, V.holds p →
      SemiRow (obj V H) (obj V i) (obj V x) (obj V g) (obj V j) := by
  let T (V : Ultra A) (x g j : Obj V) := SemiRow (obj V H) (obj V i) x g j
  obtain ⟨x,hx⟩ := Local.select (S := fun V x => ∃ g j, T V x g j)
    (fun x => Local.ex fun g => Local.ex fun j => SectionName.semi_row H i x g j)
  obtain ⟨g,hg⟩ := Local.select (S := fun V g => ∃ j, T V (obj V x) g j)
    (fun g => Local.ex fun j => SectionName.semi_row H i x g j)
  obtain ⟨j,hj⟩ := Local.select (S := fun V => T V (obj V x) (obj V g))
    (SectionName.semi_row H i x g)
  exact ⟨x,g,j,fun V hv => hj V (hg V (hx V ((h V hv).2 _ (hi V))))⟩

theorem row_receives {i : Obj U} {H X G J D T : Obj U} {I : Obj U}
    (h : SemiFamily I H) (row : SemiRow H i X G J) (m : Received H D T i) :
    ∃ L, MapsMul L D X T G := by
  obtain ⟨_,a⟩ := h.1
  obtain ⟨Y,B,L,e,k⟩ := m
  obtain ⟨eq,r⟩ := (opair_eq U).mp (a.unique e row.1)
  obtain ⟨u,_⟩ := (opair_eq U).mp r
  subst Y;subst B
  exact ⟨L,k⟩

theorem choose_receiver {α : Ordinal.{0}} (hq : ⊥ < q)
    (h : ∀ V : Ultra A, V.holds q → ∃ i ∈ ordinal V α,
      Received (obj V H) (obj V X) (obj V F) i) :
    ∃ r : A, ⊥ < r ∧ r ≤ q ∧ ∃ j : α.ToType, ∀ V : Ultra A, V.holds r →
      Received (obj V H) (obj V X) (obj V F) (obj V (check (ordLabel α j))) := by
  obtain ⟨w,hw,e⟩ := Local.lift (S := fun V => Received (obj V H) (obj V X) (obj V F))
    (SectionName.received H X F)
  have l : q ≤ ⨆ j, w (check (ordLabel α j)) := by
    refine detected fun V hv => ?_
    have hit := h V hv
    rw [ordinal,check_ordPreset,exists_mem V _ hw
      (Q := Received (obj V H) (obj V X) (obj V F)) (fun a => e a V)] at hit
    simpa only [idx,item,weight,top_inf_eq] using hit
  obtain ⟨r,hr,b,j,m⟩ := Hosts.pick hq l
  exact ⟨r,hr,b,j,fun V v => (e _ V).mpr (V.up m v)⟩

theorem point_zero {M : Hosts.Semi A} {o : Hosts.Point A} {E : Hosts.Semi.Theory A}
    (m : M.Models q E o) (h : U.holds q)
    (t : PointModel M U (obj U (pointSet M)) (obj U F)) :
    ZeroGuest (obj U (pointSet M)) (obj U F) (pt U o) := by
  have l := m.toLaws
  have a : U.holds (M.carrier o) := U.up m.zero h
  refine ⟨t.law,t.reduct l h,⟨(has_point l h o).mpr a,?_⟩,sub_injection (point_sub U M)⟩
  intro x hx
  obtain ⟨v,rfl,hv⟩ := point_rep l h hx
  have left := t.at_point _ _ a hv
  have right := t.at_point _ _ hv a
  rw [(pt_eq ..).mpr (U.up (m.left _ inf_le_left v inf_le_right) (U.meet h hv))] at left
  rw [(pt_eq ..).mpr (U.up (m.right _ inf_le_left v inf_le_right) (U.meet h hv))] at right
  exact ⟨left,right⟩
end IU.Model1636.Extension
