import IU1077PairedSides
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1077.Cap.Development.Incidence
variable {G : Type} [Group G] {f : E →* G}
namespace Sewing
namespace Pattern
variable {x : Node f} {r : List (Dart f)} {P : PreDiagram f x r}
variable (D : Pattern P)

noncomputable section

/-- A triangular address specifies the face occurrence and the cyclic
position. Exterior addresses use the forward index of the original
perimeter and contribute the opposite orientation to the enumeration. -/
abbrev Address := (D.Face × Fin 3) ⊕ Fin D.perimeter.length
def atSide : D.Address → D.Arrow
  | .inl (i,j) => D.side (D.tile i) j
  | .inr k => D.reverseArrow (D.perimeter.get k)

theorem layout :
    D.sides = D.faces.flatMap (fun a => List.ofFn (D.side a)) ++
      D.perimeter.reverse.map D.reverseArrow := by
  have h (a : MarkedFace f x) : D.outline a.rim = List.ofFn (D.side a) := by
    simp [outline,MarkedFace.rim,List.ofFn_succ,side]
  have ho : D.outline (turn D.boundary) = D.perimeter.reverse.map D.reverseArrow := by
    simp only [perimeter,outline,turn,List.map_reverse,List.map_map]; rfl
  have he : D.sides = D.faces.flatMap (fun a => D.outline a.rim) ++
      D.outline (turn D.boundary) := by
    rw [sides,ends,outline,List.map_append,List.map_flatMap]; rfl
  simp only [he,h,ho]

theorem size_sides : D.sides.length = D.faces.length * 3 + D.perimeter.length := by
  have h (l : List (MarkedFace f x)) :
      (l.flatMap (fun a => List.ofFn (D.side a))).length = l.length * 3 := by
    induction l with
    | nil => rfl
    | cons a p ih =>
      rw [List.flatMap_cons,List.length_append,List.length_ofFn,ih,List.length_cons]
      omega
  rw [D.layout,List.length_append,h,List.length_map,List.length_reverse]

theorem mem_layout (e : D.Arrow) : e ∈ D.sides ↔ ∃ a, D.atSide a = e := by
  rw [layout,List.mem_append]
  constructor
  · rintro (h|h)
    · obtain ⟨u,hu,he⟩ := List.mem_flatMap.mp h
      obtain ⟨j,hj⟩ := List.mem_ofFn.mp he
      obtain ⟨i,rfl⟩ := List.get_of_mem hu
      exact ⟨.inl (i,j),hj⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨k,rfl⟩ := List.get_of_mem (List.mem_reverse.mp ha)
    exact ⟨.inr k,rfl⟩
  rintro ⟨(⟨i,j⟩|k),rfl⟩
  · exact .inl (List.mem_flatMap.mpr ⟨_,D.tile_mem i,List.mem_ofFn.mpr ⟨j,rfl⟩⟩)
  exact .inr (List.mem_map.mpr ⟨_,List.mem_reverse.mpr (D.perimeter.get_mem k),rfl⟩)

theorem unique_address_index (a : D.Address) : ∃! i : D.Position, D.sides.get i = D.atSide a := by
  obtain ⟨i,hi⟩ := List.get_of_mem ((D.mem_layout _).mpr ⟨a,rfl⟩)
  exact ⟨i,hi,fun j hj => D.sides_nodup.get_inj_iff.mp (hj.trans hi.symm)⟩

def linear (a : D.Address) : D.Position := (D.unique_address_index a).choose

theorem linear_read (a : D.Address) : D.sides.get (D.linear a) = D.atSide a :=
  (D.unique_address_index a).choose_spec.1

theorem linear_bijective : Function.Bijective D.linear := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro i
    obtain ⟨a,ha⟩ := (D.mem_layout _).mp (D.sides.get_mem i)
    exact ⟨a,D.sides_nodup.get_inj_iff.mp ((D.linear_read a).trans ha)⟩
  simp only [Address,Position,Face,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,D.size_sides]

def indexEquiv : D.Address ≃ D.Position := Equiv.ofBijective _ D.linear_bijective

theorem atSide_injective : Function.Injective D.atSide := by
  intro a b h
  exact D.linear_bijective.1 (D.sides_nodup.get_inj_iff.mp
    ((D.linear_read a).trans (h.trans (D.linear_read b).symm)))

def pair (a : D.Address) := D.indexEquiv.symm (D.partner (D.indexEquiv a))

theorem pair_read (a : D.Address) : D.atSide (D.pair a) = D.reverseArrow (D.atSide a) := by
  have he : D.linear (D.pair a) = D.partner (D.linear a) := D.indexEquiv.apply_symm_apply _
  rw [← D.linear_read,he,D.partner_get,D.linear_read]

theorem matching : Function.Involutive D.pair ∧ ∀ a, D.pair a ≠ a := by
  refine ⟨fun a => D.atSide_injective ?_,fun a he => D.reverse_ne (D.atSide a) ?_⟩
  · rw [D.pair_read,D.pair_read,D.reverse_reverse]
  rw [← D.pair_read,he]

theorem pair_endpoints (a : D.Address) :
    D.tail (D.atSide (D.pair a)) = D.tip (D.atSide a) ∧
    D.tip (D.atSide (D.pair a)) = D.tail (D.atSide a) ∧
    D.readArrow (D.atSide (D.pair a)) = flip f (D.readArrow (D.atSide a)) := by
  rw [D.pair_read]
  exact ⟨rfl,D.tip_reverse _,D.reverse_label _⟩

end
end Pattern
end Sewing
end IU1077.Cap.Development.Incidence
