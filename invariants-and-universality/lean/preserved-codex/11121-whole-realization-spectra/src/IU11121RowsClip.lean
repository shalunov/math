import IU11121RowsInitial
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem clip_to_interval (lb : Leb V.toSets i b μ) (mono : MonotoneCuts V i T f) :
    ∃ g, Meas V.toSets i b i b g ∧ ∀ x, V.mem x i → V.mem (V.app f x) i → V.app g x = V.app f x := by
  have pr := lb.2.1
  have sig := pr.1
  obtain ⟨u,mu,hu⟩ := cuts_below lb.1 mono (V.app μ i)
  obtain ⟨v,hv⟩ := V.cut i (push f (V.env V.empty))
    (fun z => V.atPair (z 1) (z 0) (z 2)) (by int16410)
  have rv (x) : V.mem x v ↔ V.mem x i ∧ V.app f x = V.empty :=
    (hv x).trans (and_congr_right fun m =>
      ⟨fun h => map_at mono.1 h,fun eq => eq ▸ (mono.1.2 _ m).2⟩)
  have mv : V.mem v b := by
    apply initial_meas lb.1 fun _ m => ((rv _).mp m).1
    intro x y mx my le
    obtain ⟨yi,eq⟩ := (rv _).mp my
    have sub := mono.2.2 _ _ mx yi le
    rw [eq] at sub
    exact (rv _).mpr ⟨mx,empty_bound (V := V) sub⟩
  obtain ⟨A,dA⟩ := difference V.laws u v
  have mA := sig.2.2.1 _ _ _ mu mv dA
  have read (x) (mx : V.mem x i) : V.mem x A ↔ V.mem (V.app f x) i := by
    rw [dA,hu,rv,interval_full lb.1 pr (V.app f x)]
    have := mono.2.1 x mx
    tauto
  obtain ⟨R,hR⟩ := V.relate i i (push f (V.env A))
    (fun z => (V.mem (z 0) (z 3) ∧ V.atPair (z 2) (z 0) (z 1)) ∨
      (¬ V.mem (z 0) (z 3) ∧ z 1 = z 0)) (by int16410)
  obtain ⟨g,mg,ev⟩ := select hR (by
    intro x mx
    by_cases m : V.mem x A
    · exact ⟨_,(read _ mx).mp m,.inl ⟨m,(mono.1.2 _ mx).2⟩⟩
    exact ⟨_,mx,.inr ⟨m,rfl⟩⟩)
  have onA (x) (mx : V.mem x i) (m : V.mem x A) : V.app g x = V.app f x :=
    (map_at mono.1 ((ev _ mx).resolve_right (fun h => h.1 m)).2).symm
  have off (x) (mx : V.mem x i) (m : ¬ V.mem x A) : V.app g x = x :=
    ((ev _ mx).resolve_left (fun h => m h.1)).2
  refine ⟨g,IU11122.measurable_generated lb.1.2 sig mg ?_,fun x mx m => onA _ mx ((read _ mx).mpr m)⟩
  rintro a ⟨t,mt,ray⟩
  obtain ⟨e,me,he⟩ := cuts_below lb.1 mono t
  obtain ⟨l,ml,hl⟩ := cap_meas sig me mA
  obtain ⟨r,dr⟩ := difference V.laws a A
  have mr := sig.2.2.1 _ _ _ (lb.1.2.2.1 _ ⟨_,mt,ray⟩) mA dr
  obtain ⟨s,ms,un⟩ := IU11122.prefix_event_pair sig ml mr
  refine ⟨_,ms,?_⟩
  intro x
  by_cases mx : V.mem x i
  case neg => exact iff_of_false (fun h => mx (event_subset sig ms _ h)) fun h => mx h.1
  rw [un,hl,dr,he,ray,ray,and_iff_right (mg.2 _ mx).1]
  by_cases m : V.mem x A
  · rw [onA _ mx m]
    tauto
  rw [off _ mx m]
  tauto

end
end IU11121.Spectra.FreshRows
