import IUDiagram

open Set Filter Topology
namespace InvariantsUniversality.ShaniFilter

variable {n : ℕ}

theorem forget_hom : HomB Sh lowRel (@forget n) := by
  refine ⟨Measurable.subtype_mk
    (measurable_subtype_coe.fst.prodMk measurable_subtype_coe.snd.fst),?_⟩
  exact fun x y h => (recover x).symm.trans ((congrArg sUnion h).trans (recover y))

theorem prev_hom : HomB lowRel shRel (@prev n) := by
  refine ⟨Measurable.subtype_mk measurable_subtype_coe.fst,?_⟩
  cases n with
  | zero => exact fun _ _ _ => trivial
  | succ n =>
    let peel (z : Low (n+1)) : X n :=
      ⟨((fun i => z.val.1 i.castSucc),z.val.1 (Fin.last n),z.val.2),z.property⟩
    exact fun x y h => forget_hom.2 (x := peel x) (y := peel y) h

theorem singleton : Nonempty (Level 0) ∧ Subsingleton (Level 0) :=
  ⟨⟨⟨fun i => Fin.elim0 i,trivial⟩⟩,inferInstance⟩

theorem heightTwo {Y : Type} [MeasurableSpace Y] {R : Y → Y → Prop}
    {π : X 0 → Y} {g : Low 0 → Y} (e : Equivalence R)
    (f : HomB E R π) (hg : HomB lowRel R g)
    (h : ∀ᵇ x, R (π x) (g (forget x))) : ∃ y, ∀ᵇ z, R (g z) y := by
  obtain ⟨D,_,hd,k,_,hs⟩ := diagram e f hg h
  obtain ⟨p,v,hp⟩ := takeGeneric (upGeneric ((distinct_gen 0).mono fun _ a => a.2)
    (show ∀ᵇ p : Level 0, p ∈ D from hd))
  let u : D := ⟨⟨p,v⟩,hp⟩
  refine ⟨k u,?_⟩
  filter_upwards [hs] with z hz
  obtain ⟨w,hw⟩ := hz
  exact (Subsingleton.elim (⟨prev z,w⟩ : D) u) ▸ hw

/-- Canonical-Equivalences.tex, ce:thm:shani-filter. Printed height n + 2. -/
theorem failure (n : ℕ) :
    Equivalence (@E n) ∧
    @MeasurableSet _ (borel (X n × X n)) {z | E z.1 z.2} ∧
    HomB (@Sh n) E id ∧
    (∀ k (hk : k < n+2),
      ¬ Factors shRel E (fun x : X n => trunc (Nat.le_of_lt_succ hk) (forget x)) id) ∧
    ∀ {Y : Type} [MeasurableSpace Y] {R : Y → Y → Prop}, Equivalence R →
      ∀ (π : X n → Y) (g : Low n → Y), HomB E R π → HomB lowRel R g →
      (∀ᵇ x, R (π (id x)) (g (forget x))) → Factors shRel R prev g :=
  ⟨equiv_E,borel_E,⟨measurable_id,fun _ _ h => extends_Sh h⟩,
    fun _ hk => noFactor hk,fun e _ _ f hg h => diagram e f hg h⟩

end InvariantsUniversality.ShaniFilter
