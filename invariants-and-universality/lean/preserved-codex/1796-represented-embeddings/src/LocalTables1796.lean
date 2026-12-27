import SelectorReadout1796

/-! Finite determination of the packing norm in an actual Boolean face table. -/
noncomputable section
namespace IU1796.WordHost
open Cardinal Filter IU179 IU1794.Extension FixedCardinal FixedCardinal.SectionHost
open InvariantsUniversality.Omission
universe u

theorem compare_values {ι : Type u} {D L : Finset ι → Prop} (p : ℝ) (hp : 2 < p)
    (w : ι → ℝ) (x : ι →₀ ℝ) (down : ∀ ⦃s t⦄, s ⊆ t → D t → D s)
    (sub : ∀ s ⊆ x.support, D s → L s) :
    Packing.values D (normAddGroupNorm ℝ) w p x ⊆ Packing.values L (normAddGroupNorm ℝ) w p x := by
  classical
  rintro _ ⟨s,hs,rfl⟩
  let cut (A : Finset ι) := A ∩ x.support
  have le : cut ≤ id := fun _ => Finset.inter_subset_left
  refine ⟨s.image cut,⟨?_,?_⟩,?_⟩
  · intro B hB
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
    exact sub _ Finset.inter_subset_right (down (le A) (hs.1 _ hA))
  · rw [Finset.coe_image]
    exact hs.2.image_of_le (g := cut) le
  · let f := Packing.squares (normAddGroupNorm ℝ) w x
    have hbot : (∑ i ∈ (⊥ : Finset ι), f i) ^ (p / 2) = 0 := by
      rw [Finset.bot_eq_empty,Finset.sum_empty,Real.zero_rpow (by linarith)]
    unfold energy
    rw [Finset.sum_image_of_disjoint (g := fun A => (∑ i ∈ A, f i) ^ (p/2)) hbot (hs.2.mono le)]
    refine Finset.sum_congr rfl fun A _ => congrArg (fun a : ℝ => a ^ (p/2)) ?_
    apply Finset.sum_subset (le A)
    intro i hi out
    have no : i ∉ x.support := fun h => out (Finset.mem_inter.mpr ⟨hi,h⟩)
    simp [f,Packing.squares,Packing.coord,Finsupp.notMem_support_iff.mp no]

def Stable (f : Point.{u} → ℝ) : Prop :=
  ∀ b : C.{u}, b ≠ ⊥ → ∃ d : C.{u}, d ≠ ⊥ ∧ d ≤ b ∧ ∃ r, ∀ z ∈ Cohen.carrier d, f z = r

variable {X : Axis.{u}} (A : BitTable X)

theorem decide_piece (s : Finset (Gen X)) (b : C.{u}) (hb : b ≠ ⊥) :
    ∃ d : C.{u}, d ≠ ⊥ ∧ d ≤ b ∧ ∀ z ∈ Cohen.carrier d, ∀ y ∈ Cohen.carrier d,
      (sample A z).allowed s ↔ (sample A y).allowed s := by
  classical
  by_cases sm : s.card ≤ 1
  · exact ⟨b,hb,le_rfl,fun _ _ _ _ => iff_of_true (.inl sm) (.inl sm)⟩
  by_cases any : ∃ y, (sample A y).allowed s
  · obtain ⟨y,v⟩ := any
    obtain ⟨m,k,x,_,sub⟩ := v.resolve_left sm
    let c := A m x k
    have iff (z : Point.{u}) : (sample A z).allowed s ↔ z ∉ Cohen.carrier c := by
      constructor
      · intro hz hc
        have card := (sample A z).marked m k x (decide_eq_true hc) s hz
        exact sm ((Finset.card_le_card (Finset.subset_inter sub (Finset.Subset.refl s))).trans card)
      · exact fun h => .inr ⟨m,k,x,decide_eq_false h,sub⟩
    by_cases e : b ⊓ c = ⊥
    · have out (z) (hz : z ∈ Cohen.carrier b) : z ∉ Cohen.carrier c := by
        intro hc
        have m' : z ∈ Cohen.carrier (b ⊓ c) := ⟨hz,hc⟩
        rw [e] at m'
        exact m'
      exact ⟨b,hb,le_rfl,fun z hz t ht =>
        iff_of_true ((iff z).mpr (out z hz)) ((iff t).mpr (out t ht))⟩
    · exact ⟨_,e,inf_le_left,fun z hz t ht =>
        iff_of_false (fun q => (iff z).mp q hz.2) (fun q => (iff t).mp q ht.2)⟩
  · exact ⟨b,hb,le_rfl,fun z _ y _ =>
      iff_of_false (fun q => any ⟨z,q⟩) (fun q => any ⟨y,q⟩)⟩

theorem decide_many (s : Finset (Finset (Gen X))) (b : C.{u}) (hb : b ≠ ⊥) :
    ∃ d : C.{u}, d ≠ ⊥ ∧ d ≤ b ∧ ∀ z ∈ Cohen.carrier d, ∀ y ∈ Cohen.carrier d,
      ∀ i ∈ s, (sample A z).allowed i ↔ (sample A y).allowed i := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => exact ⟨b,hb,le_rfl,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨c,hc,l,h⟩ := decide_piece A i b hb
    obtain ⟨d,hd,k,m⟩ := ih c hc
    refine ⟨d,hd,k.trans l,fun z hz y hy j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|q
    · exact h _ (k hz) _ (k hy)
    · exact m _ hz _ hy j q

def length (p : ℝ) (x : Gen X →₀ ℝ) (z : Point.{u}) :=
  Packing.length (sample A z).allowed (normAddGroupNorm ℝ) (sample A z).scale p x

theorem stable {p : ℝ} (hp : 2 < p) (x : Gen X →₀ ℝ) : Stable (length A p x) := by
  intro b hb
  obtain ⟨d,hd,l,k⟩ := decide_many A x.support.powerset b hb
  obtain ⟨y,hy⟩ := Cohen.nonempty_carrier hd
  refine ⟨_,hd,l,length A p x y,fun z hz => ?_⟩
  have eq := k z hz y hy
  have e := Set.Subset.antisymm
    (compare_values p hp (sample A z).scale x (sample A z).down
      (L := (sample A y).allowed) fun i hi => (eq i (Finset.mem_powerset.mpr hi)).mp)
    (compare_values p hp (sample A z).scale x (sample A y).down
      (L := (sample A z).allowed) fun i hi => (eq i (Finset.mem_powerset.mpr hi)).mpr)
  unfold length Packing.length
  exact congrArg (fun S : Set ℝ => sSup S ^ (1/p)) e
end IU1796.WordHost
