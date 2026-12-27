import IU631Read

open IU823
open ZFSet (pair)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631
open scoped Classical
set_option maxHeartbeats 1000000
universe u v
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β} {n : ℕ}

variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ M} {b : Tag κ → ℕ} {w : U}

theorem pad (hn : 3 ≤ n) {T : Set (Tag κ)}
    (size : ∃ r : Finset (Tag κ), (r : Set (Tag κ)) ⊆ T ∧ r.card = n)
    (same : ∀ x ∈ T, ∀ y ∈ T, b x = b y)
    (t : Fin n → Tag κ) (ht : ∀ i, t i ∈ T) :
    ∃ s : Fin n → Tag κ, H b s ∧ (∀ i, s i ∈ T) ∧ (∀ i, ∃ j, t i = s j) := by
  obtain ⟨r,hr,cr⟩ := size
  let a := Finset.univ.image t
  have le : a.card ≤ n := Finset.card_image_le.trans (by simp)
  obtain ⟨u,au,ur,cu⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_union_left (s₁:=a) (s₂:=r)) le
    (cr.symm.le.trans (Finset.card_le_card Finset.subset_union_right))
  let s := u.orderEmbOfFin cu
  have hs (i : Fin n) : s i ∈ T := by
    rcases Finset.mem_union.mp (ur (u.orderEmbOfFin_mem cu i)) with ha|ha
    · obtain ⟨j,_,e⟩ := Finset.mem_image.mp ha
      rw [show s i = t j from e.symm]
      exact ht j
    · exact hr ha
  refine ⟨s,⟨s.strictMono,Fin.castLE hn,Fin.castLE_injective hn,
    fun j => same _ (hs _) _ (hs _)⟩,hs,?_⟩
  intro i
  have hi : t i ∈ Set.range s := by
    rw [show Set.range s = ↑u from u.range_orderEmbOfFin cu]
    exact au (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
  obtain ⟨j,hj⟩ := hi
  exact ⟨j,hj.symm⟩

theorem qNonempty (Z : TransitiveZF M) : Nonempty (QuotM M) := by
  have e : IU1082.real (fun _ => false) = ∅ := by
    ext z
    simp [IU1082.real]
  exact ⟨q ⟨fun _ => false,e.symm ▸ Z.empty⟩⟩

theorem singleNecessity (Z : TransitiveZF M) (h : κ.toZFSet ∈ M)
    [Infinite (Tag κ)] (hn : 3 ≤ n) (hw : Witness (X Z h) n (graph (X Z h)) w) :
    ∃ f, Criterion Z h n (fun _ => 0) f := by
  obtain ⟨u⟩ := qNonempty Z
  obtain ⟨d⟩ := (inferInstance : Nonempty (Tag κ))
  obtain ⟨f,hf,read⟩ := readBack (b:=fun _ => 0) (Num.const 0) d hw
  refine ⟨f,hf,?_⟩
  intro S hs y
  obtain ⟨t,inj,ht,e⟩ := hw.2 _ (fullProd (Q Z) hs) (u,y)
  have inf : S.Infinite := by
    obtain ⟨a,_,i,rfl⟩ := hs
    exact Set.infinite_range_of_injective i
  obtain ⟨s,good,sub,pos⟩ := pad (b:=fun _ => 0) hn (inf.exists_subset_card_eq n)
    (fun _ _ _ _ => rfl) (fun i => (t i).2) ht
  obtain ⟨x,hx⟩ := read s good t inj pos _ e
  exact ⟨x,s,good,sub,hx⟩

end IU631
