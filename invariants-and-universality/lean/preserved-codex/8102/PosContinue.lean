import PosFail

open Set
namespace FD

variable {X : ℕ → Type} [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
  {D : Small X} {E : ∀ i, Setoid (X i)} {h : ℕ}

abbrev Tests (h : ℕ) := {p : ℕ × ℕ // h ≤ p.1 ∧ p.1 < p.2}

instance (h : ℕ) : Nonempty (Tests h) := ⟨⟨(h,h+1),le_rfl, Nat.lt_succ_self _⟩⟩

def Errors (D : Small X) (E : ∀ i, Setoid (X i)) (h : ℕ)
    (W : Set (Part X univ)) (O : ℕ → Set (Part X univ)) :=
  ⋃ i : Tests h, proj E i.val.2 ⁻¹' Fail D E W (O i.val.1) i.property.2

theorem decreasing {W : Set (Part X univ)} (hw : IsGδ W) :
    ∃ O : ℕ → Set (Part X univ), (∀ n, IsOpen (O n)) ∧ Antitone O ∧ W = ⋂ n, O n := by
  obtain ⟨U,hu,rfl⟩ := hw.eq_iInter_nat
  refine ⟨fun n => ⋂ i : Iic n, U i.val, fun n => isOpen_iInter_of_finite (fun i => hu _),?_,?_⟩
  · intro n m hnm x hx
    exact mem_iInter.mpr fun i => mem_iInter.mp hx ⟨i.val, le_trans i.property hnm⟩
  · ext x
    simp only [mem_iInter]
    exact ⟨fun a _ i => a i.val, fun a n => a n ⟨n, Nat.le_refl n⟩⟩

variable [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)]

/-- The literal extension keeps the same quotient coordinates. -/
theorem continuing {W : Set (Part X univ)} {O : ℕ → Set (Part X univ)}
    (ho : ∀ n, IsOpen (O n)) (hd : Antitone O) (he : W = ⋂ n, O n)
    (u : Q E univ) (pass : u ∉ Errors D E h W O)
    (good : proj E h u ∈ q E '' Good D W h) :
    ∃ x ∈ W, q E x = u := by
  have hw : MeasurableSet W := he.symm ▸ MeasurableSet.iInter fun n => (ho n).measurableSet
  let P (n) (r : Part X (Iio n)) := r ∈ Good D W n ∧ q E r = proj E n u
  have init : ∃ r, P h r := good
  have step (n) (a : h ≤ n) (r) (hr : P n r) :
      ∃ m, ∃ l : n < m, ∃ s : Part X (Iio m),
        rest (Iio_subset_Iio l.le) s = r ∧ P m s ∧ s ∈ boxes (O n) m := by
    have inc : W ⊆ O n := he.symm ▸ iInter_subset O n
    obtain ⟨m,l,hp⟩ := exists_T D hw (ho n) inc hr.1
    have hit : ∃ s, rest (show Ico n m ⊆ Iio m from Ico_subset_Iio_self)
        (proj E m u) = q E s ∧ s ∈ T D W (O n) l r := by
      by_contra miss
      exact pass (mem_iUnion.mpr ⟨⟨(n,m),a,l⟩, r,hr.2.symm,hp,miss⟩)
    obtain ⟨s,hs,hs'⟩ := hit
    let v := (extendN X l).symm (r,s)
    have e : extendN X l v = (r,s) := (extendN X l).apply_symm_apply _
    refine ⟨m,l,v,congrArg Prod.fst e,⟨hs'.2,?_⟩,hs'.1⟩
    funext i
    rcases lt_or_ge i.val n with hi | hi
    · exact (congrFun (congrArg (fun p => q E p.1) e) (⟨i.val,hi⟩ : Iio n)).trans
        (congrFun hr.2 (⟨i.val,hi⟩ : Iio n))
    · exact (congrFun (congrArg (fun p => q E p.2) e) (⟨i.val,hi,i.property⟩ : Ico n m)).trans
        (congrFun hs.symm (⟨i.val,hi,i.property⟩ : Ico n m))
  obtain ⟨x,hx,hq⟩ := chain O hd P h init step
  refine ⟨x, he.symm ▸ mem_iInter.mpr hx, ?_⟩
  funext i
  obtain ⟨m,l,hm⟩ := hq (i.val+1)
  exact congrFun hm.2 ⟨i.val,l⟩

#print axioms decreasing
#print axioms continuing
end FD
