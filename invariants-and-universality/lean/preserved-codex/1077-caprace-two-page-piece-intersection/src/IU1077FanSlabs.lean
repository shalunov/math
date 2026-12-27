import IU1077PageArcs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

def posX (i : D.Occ) : ℝ := (i.val : ℝ)

theorem posX_lt {i j : D.Occ} (h : i < j) : D.posX i < D.posX j :=
  Nat.cast_lt.mpr h

theorem posX_le {i j : D.Occ} (h : i ≤ j) : D.posX i ≤ D.posX j :=
  Nat.cast_le.mpr h

theorem posX_injective : Function.Injective D.posX :=
  fun _ _ e => Fin.ext (Nat.cast_injective (R := ℝ) e)

/-- Left and right ends of a fan's occupied slab. The exterior starts
at the reverse of forward index zero and ends at forward index zero. -/
def slabLeft : D.SignedFace → D.Occ
  | .inl u => D.rimPos u 0
  | .inr h => D.borderPos (Fin.rev ⟨0,h.down⟩)

def slabRight : D.SignedFace → D.Occ
  | .inl u => D.rimPos u 2
  | .inr h => D.borderPos ⟨0,h.down⟩

def anchor : D.SignedFace → D.Address
  | .inl u => .inl (u,1)
  | .inr h => .inr ⟨0,h.down⟩

def centerX (s : D.SignedFace) := D.posX (D.site (D.anchor s))

def InSlab (s : D.SignedFace) (X : ℝ) :=
  D.posX (D.slabLeft s) ≤ X ∧ X ≤ D.posX (D.slabRight s)

theorem anchor_label (s : D.SignedFace) : D.faceLabel (D.anchor s) = s := by
  cases s <;> rfl

theorem anchor_orbit (a : D.Address) :
    D.signedEquiv (D.sigmaClass a) = D.faceLabel a ∧
    D.sigma.SameCycle a (D.anchor (D.faceLabel a)) :=
  ⟨rfl,(D.faceLabel_exact _ _).mpr (D.anchor_label _).symm⟩

theorem rim_coordinates (u : D.Face) :
    (D.slabLeft (.inl u)).val = D.offset u.val + D.stemWidth u ∧
    D.centerX (.inl u) = ((D.offset u.val + D.stemWidth u + 1 : ℕ) : ℝ) ∧
    (D.slabRight (.inl u)).val = D.offset u.val + D.stemWidth u + 2 := by
  simp only [slabLeft,slabRight,centerX,anchor,site,posX,D.rim_val]
  exact ⟨rfl,rfl,rfl⟩

theorem exterior_rank (k : Fin D.perimeter.length) :
    (D.site (.inr k)).val = D.offset D.faces.length + k.rev.val := by
  rw [site,D.border_val,D.full_offset,Fin.val_rev,← D.border_size]
  omega

theorem exterior_ranks (h : PLift (0 < D.perimeter.length)) :
    (D.slabLeft (.inr h)).val = D.offset D.faces.length ∧
    (D.slabRight (.inr h)).val = D.offset D.faces.length + (D.perimeter.length-1) ∧
    D.centerX (.inr h) = D.posX (D.slabRight (.inr h)) := by
  have h₁ := D.exterior_rank (Fin.rev ⟨0,h.down⟩)
  rw [Fin.rev_rev] at h₁
  exact ⟨h₁,D.exterior_rank ⟨0,h.down⟩,rfl⟩

theorem exterior_serial (i : Fin D.perimeter.length) :
    (D.site (D.onExterior i)).val = D.offset D.faces.length + i.val ∧
    D.sigma (D.onExterior i) = D.onExterior (cyclicNext i) := by
  have h := D.exterior_rank i.rev
  rw [Fin.rev_rev] at h
  exact ⟨h,D.onExterior_step i⟩

theorem site_slab (a : D.Address) : D.InSlab (D.faceLabel a) (D.posX (D.site a)) := by
  refine ⟨D.posX_le ?_,D.posX_le ?_⟩
  · rcases a with ⟨u,i⟩|k
    · rw [Fin.le_def,faceLabel,(D.rim_coordinates u).1,site,D.rim_val]
      omega
    rw [Fin.le_def,faceLabel,(D.exterior_ranks _).1,D.exterior_rank]
    omega
  rcases a with ⟨u,i⟩|k
  · rw [Fin.le_def,faceLabel,(D.rim_coordinates u).2.2,site,D.rim_val]
    omega
  rw [Fin.le_def,faceLabel,(D.exterior_ranks _).2.1,D.exterior_rank]
  omega

theorem center_slab (s : D.SignedFace) : D.InSlab s (D.centerX s) := by
  have h := D.site_slab (D.anchor s)
  rwa [D.anchor_label] at h

theorem slab_before {u v : D.Face} (h : u < v) :
    D.slabRight (.inl u) < D.slabLeft (.inl v) := by
  have e := D.local_before u h (D.localRim u 2) (D.localRim v 0)
  rw [D.local_rim_pos,D.local_rim_pos] at e
  exact e

theorem slab_before_outside (u : D.Face) (h : PLift (0 < D.perimeter.length)) :
    D.slabRight (.inl u) < D.slabLeft (.inr h) := by
  have e := D.local_before_border u (D.localRim u 2) (Fin.rev ⟨0,h.down⟩)
  rw [D.local_rim_pos] at e
  exact e

theorem slab_unique {s t : D.SignedFace} {X : ℝ}
    (hs : D.InSlab s X) (ht : D.InSlab t X) : s = t := by
  have a : ¬ D.slabRight s < D.slabLeft t := fun h =>
    (D.posX_lt h).not_ge (ht.1.trans hs.2)
  have b : ¬ D.slabRight t < D.slabLeft s := fun h =>
    (D.posX_lt h).not_ge (hs.1.trans ht.2)
  rcases s with u|p <;> rcases t with v|q
  · exact congrArg Sum.inl (le_antisymm (le_of_not_gt (fun h => b (D.slab_before h)))
      (le_of_not_gt (fun h => a (D.slab_before h))))
  · exact (a (D.slab_before_outside u q)).elim
  · exact (b (D.slab_before_outside v p)).elim
  exact congrArg Sum.inr (Subsingleton.elim p q)

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
