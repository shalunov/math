import Packing1633

/-! §16.3.3. Locality and pullback of Boolean-valued codes for countable
unions of closed sets. The same coordinate map works at all positions. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1633
universe u
variable {I B : Type u} [CompleteBooleanAlgebra B]

private theorem cutCompl {p a b : B} (h : p ⊓ a = p ⊓ b) : p ⊓ aᶜ = p ⊓ bᶜ := by
  simpa only [compl_inf, inf_sup_left, inf_compl_eq_bot, bot_sup_eq] using
    congrArg (fun v : B => p ⊓ vᶜ) h

private theorem hitMono {p : B} {x y : I → RealName B} (h : ∀ i, Agree p (x i) (y i))
    (c : Cylinder I) : p ⊓ hit c x ≤ hit c y := by
  refine le_iInf fun a => ?_
  have e : p ⊓ lit (x a.val.1 a.val.2.1) a.val.2.2 =
      p ⊓ lit (y a.val.1 a.val.2.1) a.val.2.2 := by
    cases a.val.2.2
    · exact cutCompl (h _ _)
    · exact h _ _
  exact (inf_le_inf_left _ (iInf_le _ a)).trans (e.le.trans inf_le_right)

theorem openValue_ext (w : Cylinder I → B) : Extensional (openValue w) := by
  intro p x y h
  rw [openValue, openValue, inf_iSup_eq, inf_iSup_eq]
  refine iSup_congr fun c => ?_
  have e : p ⊓ hit c x = p ⊓ hit c y :=
    le_antisymm (le_inf inf_le_left (hitMono h _)) (le_inf inf_le_left
      (hitMono (p := p) (x := y) (y := x) (fun i n => (h i n).symm) _))
  rw [inf_left_comm, e, inf_left_comm]

theorem fsigma_ext {T : Test B I} (h : FSigma T) : Extensional T := by
  obtain ⟨w, hw⟩ := h
  intro p x y e
  rw [hw x, hw y, inf_iSup_eq, inf_iSup_eq]
  exact iSup_congr fun m => cutCompl (openValue_ext (w m) p x y e)

def onRow (j : ℕ) (a : I × ℕ × Bool) : I × ℕ × Bool :=
  (a.1, Nat.pair j a.2.1, a.2.2)

def rowCylinder (j : ℕ) (c : Cylinder I) : Cylinder I := by
  classical
  exact c.image (onRow j)

theorem hit_row (j : ℕ) (c : Cylinder I) (x : I → RealName B) :
    hit (rowCylinder j c) x = hit c (fun i => row (x i) j) := by
  classical
  apply le_antisymm
  · exact le_iInf fun a => iInf_le (fun b : rowCylinder j c =>
      lit (x b.val.1 b.val.2.1) b.val.2.2)
      ⟨onRow j a.val, Finset.mem_image_of_mem _ a.property⟩
  · refine le_iInf fun a => ?_
    obtain ⟨b,hb⟩ := a
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
    exact iInf_le (fun b : c => lit (row (x b.val.1) j b.val.2.1) b.val.2.2) ⟨z,hz⟩

/-- Move all the weight of a cylinder to its inverse image under row j. -/
def rowWeight (j : ℕ) (w : Cylinder I → B) (d : Cylinder I) : B :=
  ⨆ c : {c : Cylinder I // rowCylinder j c = d}, w c.val

theorem openValue_row (j : ℕ) (w : Cylinder I → B) (x : I → RealName B) :
    openValue (rowWeight j w) x = openValue w (fun i => row (x i) j) := by
  apply le_antisymm
  · refine iSup_le fun d => ?_
    rw [rowWeight, iSup_inf_eq]
    refine iSup_le fun c => le_iSup_of_le c.val ?_
    rw [← hit_row, c.property]
  · refine iSup_le fun c => le_iSup_of_le (rowCylinder j c) ?_
    rw [hit_row]
    exact inf_le_inf_right _ (le_iSup (fun d : {d : Cylinder I //
      rowCylinder j d = rowCylinder j c} => w d.val) ⟨c,rfl⟩)

/-- Fixed countable disjunction. The row for (n,k) supplies all the
labels offered to the stage-n test on its kth try. -/
def combined (T : ℕ → Test B I) : Test B I :=
  fun x => ⨆ n, ⨆ k, T n (fun i => row (x i) (Nat.pair n k))

theorem combined_fsigma {T : ℕ → Test B I} (h : ∀ n, FSigma (T n)) :
    FSigma (combined T) := by
  choose w hw using h
  let W := fun j : ℕ => rowWeight j.unpair.1 (w j.unpair.1.unpair.1 j.unpair.2)
  refine ⟨W, fun x => ?_⟩
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun k => ?_
    rw [hw]
    refine iSup_le fun m => le_iSup_of_le (Nat.pair (Nat.pair n k) m) ?_
    simp only [W, Nat.unpair_pair, openValue_row, le_refl]
  · refine iSup_le fun j => le_iSup_of_le j.unpair.1.unpair.1
      (le_iSup_of_le j.unpair.1.unpair.2 ?_)
    rw [hw, Nat.pair_unpair]
    exact le_iSup_of_le j.unpair.2 (by simp only [W, openValue_row, le_refl])

open IU1631
/-- Every stage and antichain slot determines a ground colour target.
All the independent labels at a fixed key are bundled into one stream. -/
theorem combined_universal {E : Type u} {X : I → Type u} {π : ∀ i, E → X i}
    {κ : Cardinal.{u}} {F : (I → Color κ) → Color κ} (hF : Ground π F)
    (x : Color κ → RealName B) (e : ℕ → Color κ → B) (T : ℕ → Test B I)
    (trace : ∀ n (t : I → Color κ), T n (fun i => x (t i)) = e n (F t))
    (read : ∀ b, ∃ d : ℕ → ℕ → Color κ, b = ⨆ n, ⨆ k, e n (d n k)) :
    Universal π (combined T) := by
  intro a
  choose d hd using fun z => read (a z)
  choose f hf using fun n k => hF (fun z => d z n k)
  let g := fun i (y : X i) => bundle (fun j => x (f j.unpair.1 j.unpair.2 i y))
  refine ⟨g, fun z => (hd z).trans ?_⟩
  refine iSup_congr fun n => iSup_congr fun k => ?_
  simp only [g, row_bundle, Nat.unpair_pair]
  rw [trace n (fun i => f n k i (π i z)), hf n k z]

end IU1633
end

#print axioms IU1633.fsigma_ext
#print axioms IU1633.combined_fsigma
#print axioms IU1633.combined_universal
