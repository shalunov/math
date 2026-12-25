import MarkerSpec
import MarkerUnique

/-! Marker, Proposition 2.4 and Lemma 2.5. Read the countable
elementary copy and its isomorphism invariant from its Henkin enumeration. -/
open FirstOrder
open scoped FirstOrder
namespace IU.Ch5.Marker
variable {L : Language.{0,0}} {M : Type} [L.Structure M]
    (D : Coding L M) (s : ℕ → RealCode) (h : ℕ → M)

def Full : Prop := ∀ k (a : Fin k → ℕ) task j,
    (∃ z, Request D task (s j) (h ∘ a) z) → ∃ i, Request D task (s j) (h ∘ a) (h i)

def Projects (S : Set RealCode) : Prop := ∀ {n k : ℕ} (a : Fin k → Fin n) p,
    p ∈ S → D.proj a p ∈ S

def Internal : Prop := ∀ n (a : Fin n → ℕ), D.code n (h ∘ a) ∈ Set.range s

def Presents {T : L.Theory} (m : NatModel T) (f : ℕ → M) : Prop :=
  ∀ n φ a, m.truth n φ a ↔ φ.Realize (f ∘ a)

theorem cons_map {n : ℕ} (f : ℕ → M) (i : ℕ) (a : Fin n → ℕ) :
    f ∘ Fin.cons i a = Fin.cons (f i) (f ∘ a) := by
  funext k
  cases k using Fin.cases <;> simp

theorem realizes (hp : Projects D (Set.range s)) (full : Full D s h) (n : ℕ)
    (x : Fin n → M) (hx : D.code n x ∈ Set.range s) :
    ∃ a, D.code n (h ∘ a) = D.code n x := by
  induction n with
  | zero => exact ⟨Fin.elim0,congrArg _ (Subsingleton.elim _ _)⟩
  | succ n ih =>
    have ht := hp (Fin.succ : Fin n → Fin (n+1)) _ hx
    rw [D.project] at ht
    obtain ⟨a,ha⟩ := ih (x ∘ Fin.succ) ht
    obtain ⟨w,hw⟩ := D.extend n _ _ ha.symm (x 0)
    rw [show Fin.cons (x 0) (x ∘ Fin.succ) = x by
      funext k; cases k using Fin.cases <;> simp] at hw
    obtain ⟨j,hj⟩ := hx
    obtain ⟨i,hi⟩ := full n a none j ⟨w,hw.symm.trans hj.symm⟩
    refine ⟨Fin.cons i a,?_⟩
    rw [cons_map]
    exact Eq.trans (show _ = s j from hi) hj

variable {D s h} {T : L.Theory}

theorem extends_of_full {u v : NatModel T} {g : ℕ → M} {t : ℕ → RealCode}
    (hu : Presents u h) (hv : Presents v g) (ins : Internal D s h) (full : Full D t g)
    (sub : Set.range s ⊆ Set.range t) : Extends u v := by
  intro n x y hxy z
  have base := (D.equal n (h ∘ x) (g ∘ y)).mpr fun φ =>
    (hu n φ x).symm.trans ((hxy φ).trans (hv n φ y))
  obtain ⟨w,hw⟩ := D.extend n _ _ base (h z)
  have ht := sub (ins (n+1) (Fin.cons z x))
  rw [cons_map] at ht
  obtain ⟨j,hj⟩ := ht
  obtain ⟨i,hi⟩ := full n y none j ⟨w,hw.symm.trans hj.symm⟩
  refine ⟨i,fun φ => (hu _ φ _).trans (Iff.trans ?_ (hv _ φ _).symm)⟩
  rw [cons_map, cons_map]
  exact (D.equal _ _ _).mp (hj.symm.trans (Eq.symm (show _ = t j from hi))) φ

theorem same_range {u v : NatModel T} {g : ℕ → M} {t : ℕ → RealCode}
    (hu : Presents u h) (hv : Presents v g)
    (iu : Internal D s h) (iv : Internal D t g) (fu : Full D s h) (fv : Full D t g)
    (eq : Set.range s = Set.range t) : NatIso u v := by
  apply unique _ (extends_of_full hu hv iu fv eq.le) (extends_of_full hv hu iv fu eq.ge)
  intro φ
  rw [hu,hv]
  exact iff_of_eq (congrArg φ.Realize (Subsingleton.elim _ _))

theorem type_invariant {u v : NatModel T} {g : ℕ → M} {t : ℕ → RealCode}
    (hu : Presents u h) (hv : Presents v g) (iv : Internal D t g)
    (fu : Full D s h) (hp : Projects D (Set.range s)) (e : NatIso u v)
    (n : ℕ) (x : Fin n → M) (hx : D.code n x ∈ Set.range s) :
    D.code n x ∈ Set.range t := by
  obtain ⟨a,ha⟩ := realizes D s h hp fu n x hx
  obtain ⟨d,hd⟩ := (natural_iso _ _).mp e
  have htype : D.code n (h ∘ a) = D.code n (g ∘ d ∘ a) :=
    (D.equal _ _ _).mpr fun φ => (hu _ φ _).symm.trans ((hd _ φ _).trans (hv _ φ _))
  rw [← ha,htype]
  exact iv n (d ∘ a)


variable [Countable L.Symbols]

private theorem emptyChosen (L : Language.{0,0}) (M : Type) [L.Structure M] :
    Chosen L (@Eq M) (Empty.elim : Empty → M) where
  equiv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  defined := Set.empty_definable_iff.mpr ⟨(Language.Term.var false).equal
    (Language.Term.var true), by ext; simp; rfl⟩
  distinct := fun {i} => i.elim
  separated := fun i => i.elim
  infinite := fun i => i.elim

theorem model_of_full (T : L.Theory) [M ⊨ T]
    (inj : Function.Injective h) (full : Full D s h) :
    ∃ u : NatModel T, Presents u h := by
  let S := (emptyChosen L M).theory
  have he : Elementary S (Set.range h) := by
    intro α _ P hp x hx hw
    obtain ⟨φ,hφ⟩ := Set.empty_definable_iff.mp (show (∅ : Set M).Definable L P from hp)
    obtain ⟨a,ha⟩ := Classical.axiomOfChoice hx
    obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin α
    let g := plug (0 : Fin (n+1)) (Fin.succ ∘ e)
    have cut (z : M) :
        (φ.relabel g).Realize (Fin.cons z (h ∘ a ∘ e.symm)) ↔ P (plug z x) := by
      have eq : Fin.cons z (h ∘ a ∘ e.symm) ∘ g = plug z x := by
        funext i
        cases i with
        | none => simp [g,plug]
        | some i => simp [g,plug,ha]
      rw [Language.Formula.realize_relabel,eq,show P = Set.ofPred φ.Realize from hφ]
      rfl
    obtain ⟨y,hy⟩ := hw
    obtain ⟨m,hm⟩ := full n (a ∘ e.symm) (some (φ.relabel g)) 0 ⟨y,(cut y).mpr hy⟩
    exact ⟨h m,Set.mem_range_self m,(cut _).mp hm⟩
  let q : Models S ℕ := ⟨diagram S h,h,inj,he,rfl⟩
  obtain ⟨f,fi,fq,N,hN⟩ := elementary_realization L S (fun _ _ _ p => p) q
  let g (i : ℕ) : N := ⟨f i, show f i ∈ (N : Set M) by rw [hN]; exact Set.mem_range_self _⟩
  have bij : Function.Bijective g := by
    constructor
    · exact fun _ _ p => fi (congrArg Subtype.val p)
    · intro x
      have mem : x.val ∈ Set.range f := hN ▸ x.property
      obtain ⟨i,hi⟩ := mem
      exact ⟨i,Subtype.ext hi⟩
  let d := (Equiv.ofBijective g bij).symm
  let := d.inducedStructure (L := L)
  let m : N ≃[L] ℕ := d.inducedStructureEquiv
  have sat : ℕ ⊨ T := (m.toElementaryEmbedding.theory_model_iff T).mp
    ((N.theory_model_iff T).mpr ‹M ⊨ T›)
  refine ⟨⟨_,sat⟩, fun n φ x => ?_⟩
  have hf : φ.Realize (f ∘ x) ↔ φ.Realize (h ∘ x) := by
    let p : ↥(S.D (Fin n)) := ⟨fun y => φ.Realize y,Set.empty_definable_iff.mpr ⟨φ,rfl⟩⟩
    exact iff_of_eq (congrArg (fun g : Code S ℕ => g n p x) fq)
  exact (m.symm.toElementaryEmbedding.map_formula φ x).symm.trans
    ((N.subtype.map_formula φ (g ∘ x)).symm.trans hf)

theorem borel_model (T : L.Theory) [M ⊨ T] (f : (ℕ → RealCode) → ℕ → M)
    (inj : ∀ s, Function.Injective (f s))
    (full : ∀ s, Full D s (f s))
    (borel : ∀ n a, Measurable fun s => D.code n (f s ∘ a)) :
    ∃ μ : (ℕ → RealCode) → NatModel T, Measurable μ ∧ ∀ s, Presents (μ s) (f s) := by
  choose μ spec using fun s => model_of_full T (inj s) (full s)
  refine ⟨μ,measurable_models ?_,spec⟩
  intro n φ x
  have eq : (fun s => (μ s).truth n φ x) =
      (fun s => D.test n φ (D.code n (f s ∘ x)) = true) :=
    funext fun s => propext ((spec s n φ x).trans (D.truth n φ _).symm)
  rw [eq,← measurableSet_setOfPred]
  exact ((D.continuous_test n φ).measurable.comp (borel n x)) (measurableSet_singleton true)

end IU.Ch5.Marker

#print axioms IU.Ch5.Marker.realizes
#print axioms IU.Ch5.Marker.same_range
#print axioms IU.Ch5.Marker.type_invariant
#print axioms IU.Ch5.Marker.borel_model
