import IU931MillerIndexed

/-! Exclusivity of the indexed graph alternative. A prescribed label
occurs inside every cylinder, which rules out a nonmeager color cell. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set Function Filter PiNat MeasureTheory
open JPCube (Cantor)

universe u
variable {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

theorem indexed_incompatible {R : ℕ → ℕ → Set (X × X)}
    (col : IndexColor R) (hom : IndexedHom R) : False := by
  obtain ⟨B,c,mb,cov,mc,proper⟩ := col
  obtain ⟨k,f,s,φ,cφ,rich,edge⟩ := hom
  let D (p : ℕ × ℕ) := {x : Cantor | φ x ∈ B p.1 ∧ c p.1 (f p.1) (φ x) = p.2}
  have large : ∃ p, ¬ IsMeagre (D p) := by
    by_contra! h
    apply not_isMeagre_of_isOpen (isOpen_univ (X := Cantor)) univ_nonempty
    apply (isMeagre_iUnion h).mono
    intro x _
    obtain ⟨i,hi⟩ := cov (φ x)
    exact mem_iUnion.mpr ⟨(i,c i (f i) (φ x)),hi,rfl⟩
  obtain ⟨⟨i,j⟩,big⟩ := large
  have md : MeasurableSet (D (i,j)) :=
    ((mb i).preimage cφ.measurable).inter ((measurableSet_singleton j).preimage
      ((mc i (f i)).comp cφ.measurable))
  obtain ⟨U,op,eq⟩ := md.residualEq_isOpen
  have good := eventuallyEqSet_iff.mp eq
  have ne : U.Nonempty := by
    by_contra h
    exact big (good.mono fun x hx ha => h ⟨x,hx.mp ha⟩)
  obtain ⟨u,hu⟩ := ne
  obtain ⟨l,_,inside⟩ := JPCube.exists_prefix op hu 0
  obtain ⟨n,hn,kn,pref⟩ := rich i l u
  have hit (x : Cantor) (hx : ∀ r < n, x r = s n r) : x ∈ U :=
    inside (mem_cylinder_iff.mpr fun r hr => (hx r (hr.trans_le hn)).trans (pref r hr))
  let F := JPCube.flipHomeomorph {n}
  let b := update (s n) n false
  have both := good.and ((tendsto_residual_of_isOpenMap F.continuous F.isOpenMap).eventually good)
  obtain ⟨x,hx,h0,h1⟩ := (dense_of_mem_residual both).inter_open_nonempty (cylinder b (n+1))
    (isOpen_cylinder (fun _ => Bool) b (n+1)) ⟨b,self_mem_cylinder _ _⟩
  have xpre (r) (hr : r < n) : x r = s n r :=
    (mem_cylinder_iff.mp hx r (Nat.lt_succ_of_lt hr)).trans (update_of_ne hr.ne _ _)
  have xf : x n = false := (mem_cylinder_iff.mp hx n (Nat.lt_succ_self _)).trans
    (update_self n false (s n))
  have yt : F x n = true := by
    change JPCube.flip {n} x n = true
    simp [JPCube.flip,xf]
  have same (r) (hr : r ≠ n) : x r = F x r := by
    change x r = JPCube.flip {n} x r
    simp [JPCube.flip,hr]
  have hxD := h0.mpr (hit x xpre)
  have hyD := h1.mpr (hit (F x) fun r hr => (same r hr.ne).symm.trans (xpre r hr))
  have e := edge n x (F x) xpre xf yt same
  rw [kn] at e
  exact proper i (f i) _ hxD.1 _ hyD.1 e (hxD.2.trans hyD.2.symm)

theorem indexed_xor [PolishSpace X] (R : ℕ → ℕ → Set (X × X))
    (ana : ∀ i j, AnalyticSet (R i j)) (inc : ∀ i, Monotone (R i)) :
    Xor (IndexColor R) (IndexedHom R) := by
  rw [xor_iff_not_iff]
  intro iff
  rcases indexed_alternative R ana inc with col | hom
  · exact indexed_incompatible col (iff.mp col)
  · exact indexed_incompatible (iff.mpr hom) hom

end InvariantsUniversality.ProductsAndOrbit931
