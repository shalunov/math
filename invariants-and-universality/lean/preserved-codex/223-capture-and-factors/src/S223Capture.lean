import S223Frozen
open IU16410 IU823FO IU821FO IU222FO IU221FO Classical
noncomputable section
namespace IU223FO.Lists
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z e B : M.obj} {n m w b : N M}

theorem blend_splice (h : ∀ z, M.mem z F ↔ M.mem z I ∧ serial M e z < n)
    (x y : Real M) :
    sample I e (blend n x y) =
      splice M I F (sample I e x) (sample I e y) := by
  apply rows_eq (sample_rows _ _ _) (spliced _ _ _ _ _)
  intro i hi
  rw [splice_at hi,h,and_iff_right hi]
  apply Real.by_bit
  intro j
  rw [sample_bit hi,blend_bit,lo_cp]
  split <;> rw [sample_bit hi]

/-- Finite capture for arbitrary internal row-tail invariant real
lists. Both the head definition and the independent complement retain
the original index set, including unused bits of an arbitrary numbering. -/
theorem capture_of_ad (ad : AD M) (c : CountableIn M I) : CaptureFor M I := by
  intro B l
  apply byContradiction
  intro bad
  obtain ⟨e,num⟩ := c
  obtain ⟨W,C,b,h,d⟩ := marked_piece ad num l bad
  obtain ⟨i,p,v⟩ := missed_lower ad l d h
  obtain ⟨y,U,u,k⟩ := fixed_filler ad (W:=W) (C:=C) (n:=i) (p:=p) v
  obtain ⟨F,f,s,q⟩ := finite_preimage num (lo p)
  let P := Collision M I F B (sample I e y)
  have a : Region M (fun x => P (sample I e x)) :=
    fun r => collisionD _ _ _ _ (sampleD r I e)
  have null := no_collision ad ⟨e,num⟩ l ⟨f,s⟩ (sample I e y)
  have thin := (Dyadic.sample_null ad num (P:=P) a).mp null
  apply (large_iff _ _).mp u
  apply (thin _).sub
  intro x hx
  obtain ⟨z,o,j⟩ := hit_missed (x:=x) (y:=offset p x y) d (k _ hx)
  have flip : RowTail (offset p x y) (blend (lo p) x y) :=
    blend_tail _ (add_tail x (unword p) (lo p)) _
  rw [l.2 _ _ (sample_rows _ _ _) (sample_rows _ _ _) (Dyadic.sample_flip I e flip),
    blend_splice q] at j
  exact ⟨z,o,j⟩

end IU223FO.Lists
