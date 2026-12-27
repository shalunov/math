import TableCount1794

/-! The literal projections of the finite face system. Full-domain raw keys are not a trace through a hull. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1632
variable {I : Type (u+1)} [Nontrivial I] {X : I → Type (u+1)} {s₀ : Spaces.{u}}

def faceEdges (X : I → Type (u+1)) : Obj.{u} := .mk (Tuple X × I) fun p =>
  tag3 (Raw.label (coord X p.1)) (Raw.label p.2) (Raw.label (tag X p.1 p.2))

theorem coord_inj {x y : Tuple X} (h : (Raw.label (coord X x)).Equiv (Raw.label (coord X y))) :
    x = y := congrArg (fun s : sites X => s.2) (Raw.label_inj _ _ h)

theorem exact_edge (x : Tuple X) (i : I) (y : Obj.{u}) :
    tag3 (Raw.label (coord X x)) (Raw.label i) y ∈ faceEdges X ↔
      y.Equiv (Raw.label (tag X x i)) := by
  rw [PSet.mem_def]
  constructor
  · rintro ⟨⟨z,j⟩,h⟩
    obtain ⟨e',t⟩ := groundPair_inj h
    obtain ⟨ex,ei⟩ := groundPair_inj e'
    have : x = z := coord_inj ex
    have : i = j := Raw.label_inj _ _ ei
    subst z j
    exact t
  · exact fun h => ⟨(x,i),pairSet_congr (.refl _) h⟩

theorem face_separator {x y : Tuple X}
    (h : ∀ i, (Raw.label (tag X x i)).Equiv (Raw.label (tag X y i))) : x = y := by
  funext i
  obtain ⟨j,hj⟩ := exists_ne i
  have t : dropFace X j x = dropFace X j y :=
    eq_of_heq (Sigma.mk.inj (Raw.label_inj _ _ (h j))).2
  exact congrFun t ⟨i,Ne.symm hj⟩

theorem all_sites (h : x ∈ keys (sites X)) :
    ∃ z : Tuple X, x.Equiv (Raw.label (coord X z)) := by
  obtain ⟨⟨⟨⟩,z⟩,e'⟩ := (keys_enum _).all _ |>.mp h
  exact ⟨z,e'⟩

theorem Ground.assignment (d : Ground V) (hk : K ∈ V) (ord : OrdinalDomain K)
    (ha : a ∈ V) (small : SetAtMost V a K) :
    ∃ F ∈ V, SetFunction a K F ∧
      ∀ i ∈ K, ∀ x ∈ a, ∀ y ∈ a, pairSet x i ∈ F → pairSet y i ∈ F → x.Equiv y := by
  obtain ⟨t,ht,u,v⟩ := small
  have fm : Binary V (fun x i => pairSet i x ∈ t) := by unfold Binary; ground_formula
  obtain ⟨E,he,_,m⟩ := d.relation ha hk _ fm (fun _ _ _ _ x y =>
    (PSet.Mem.congr_left (pairSet_congr y x)).mp)
  obtain ⟨F,hf,r,s⟩ := d.first_values ha hk ord he (fun x hx => by
    obtain ⟨_,hi,e'⟩ := v _ hx
    exact ⟨_,hi,(m _ hx _ hi).mpr e'⟩)
  exact ⟨_,hf,r,fun _ hi _ hx _ hy a b => u _ hi _ hx _ hy ((m _ hx _ hi).mp (s _ a))
    ((m _ hy _ hi).mp (s _ b))⟩

end IU1794.Extension.Internal.Ordinary.Total
end
