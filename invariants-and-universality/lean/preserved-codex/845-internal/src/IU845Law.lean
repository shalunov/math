import IU845Statement
import IU845Sets

namespace IU845
universe u
variable {M : Type u} [L.Structure M]
variable {w C coin z o Y q U τ : M}

def Bit (z o : M) (p : Prop) (v : M) := (p ∧ v = o) ∨ (¬ p ∧ v = z)

theorem ZF.bitGraph (Z : ZF M) (a z o : M) (P : M → Prop)
    (dp : D (fun v : Fin 1 → M => P (v 0))) :
    ∃ f, Graph f (fun x => x ∈ₘ a) (fun v => v = z ∨ v = o) ∧
      ∀ x, x ∈ₘ a → ∀ v, At f x v ↔ Bit z o (P x) v := by
  have h : D (fun v : Fin 2 → M => P (v 0)) :=
    Set.Definable.preimage_comp (fun _ : Fin 1 => (0 : Fin 2)) dp
  apply Z.formGraph a (fun x v => Bit z o (P x) v)
  · unfold Bit
    exact dOr (dAnd h (dEq (atomVar 1) (atomParam o)))
      (dAnd (dNot h) (dEq (atomVar 1) (atomParam z)))
  · intro x _
    by_cases hp : P x
    · exact ⟨o,.inl ⟨hp,rfl⟩,fun _ e => e.elim And.right fun e' => (e'.1 hp).elim⟩
    · exact ⟨z,.inr ⟨hp,rfl⟩,fun _ e => e.elim (fun e' => (hp e'.1).elim) And.right⟩
  · rintro x _ v (⟨_,rfl⟩|⟨_,rfl⟩)
    · exact .inr rfl
    · exact .inl rfl

theorem ZF.indicator (Z : ZF M) (z o Y U : M) : ∃ τ, Indicator z o Y U τ := by
  obtain ⟨p,hp⟩ := Z.power Y
  obtain ⟨τ,ht,h⟩ := Z.bitGraph p z o (fun a => a ∈ₘ U) (dMem (atomVar 0) (atomParam U))
  have e : (fun x => x ∈ₘ p) = (fun x => Sub x Y) := funext fun x => propext (hp x)
  rw [e] at ht
  exact ⟨τ,ht,fun x hx => h x ((hp x).mpr hx)⟩

theorem Scope.distinct (s : Scope w C coin z o Y q) (Z : ZF M) : o ≠ z := by
  obtain ⟨⟨⟨⟨a,ha,haz⟩,hs⟩,_⟩,_,_,he,ho,_⟩ := s
  obtain ⟨b,hb,hbz⟩ := hs a haz
  obtain ⟨p,hp⟩ := Z.hasOP a b
  have hpo := (ho p).mpr ⟨a,b,haz,hbz,(hb a).mpr (.inr rfl),hp⟩
  exact fun h => he p (h ▸ hpo)

theorem UF.notEmpty (hu : UF Y U) {A : M} (h : A ∈ₘ U) : ¬EmptySet A := hu.2.2.1 A h
theorem UF.up (hu : UF Y U) {A B : M} (h : A ∈ₘ U) (h' : Sub A B)
    (k : Sub B Y) : B ∈ₘ U := hu.2.2.2.1 A B h h' k
theorem UF.meet (hu : UF Y U) {A B D : M} (h : A ∈ₘ U) (k : B ∈ₘ U)
    (e : Intersection A B D) : D ∈ₘ U := hu.2.2.2.2.1 A B D h k e
theorem UF.diff (hu : UF Y U) {A B : M} (h : Sub A Y) (e : Diff Y A B) :
    B ∈ₘ U ↔ ¬ A ∈ₘ U := hu.2.2.2.2.2 A B h e

theorem UF.notDisjoint (hu : UF Y U) (Z : ZF M) {A B : M} (ha : A ∈ₘ U) (hb : B ∈ₘ U) :
    ¬ Disjoint A B := by
  obtain ⟨D,hd⟩ := Z.hasInter A B
  intro h
  exact hu.notEmpty (hu.meet ha hb hd) fun x hx => (hd x).mp hx |>.elim (h x)

theorem UF.unionRight (hu : UF Y U) (Z : ZF M) {A B T : M}
    (ha : Sub A Y) (hb : Sub B Y) (h : Union A B T) (bad : ¬ A ∈ₘ U) :
    T ∈ₘ U ↔ B ∈ₘ U := by
  obtain ⟨D,hd⟩ := Z.hasDiff Y A
  obtain ⟨K,hk⟩ := Z.hasInter T D
  constructor
  · intro ht
    apply hu.up (hu.meet ht ((hu.diff ha hd).mpr bad) hk) _ hb
    intro i hi
    obtain ⟨it,id'⟩ := (hk i).mp hi
    exact ((h i).mp it).resolve_left ((hd i).mp id').2
  · exact fun b => hu.up b (fun i hi => (h i).mpr (.inr hi))
      (fun i hi => ((h i).mp hi).elim (ha i) (hb i))

theorem Indicator.value (ind : Indicator z o Y U τ) {A v : M} (hv : At τ A v) :
    Bit z o (A ∈ₘ U) v := (ind.2 A (ind.1.pair hv).1 v).mp hv

theorem Indicator.atZero (ind : Indicator z o Y U τ) (ne : o ≠ z) {A : M} (h : Sub A Y) :
    At τ A z ↔ ¬ A ∈ₘ U := by
  rw [ind.2 A h]
  exact ⟨fun e => e.elim (fun h' => (ne h'.2.symm).elim) And.left,
    fun e => .inr ⟨e,rfl⟩⟩

theorem Indicator.atOne (ind : Indicator z o Y U τ) (ne : o ≠ z) {A : M} (h : Sub A Y) :
    At τ A o ↔ A ∈ₘ U := by
  rw [ind.2 A h]
  exact ⟨fun e => e.elim And.left (fun h' => (ne h'.2).elim),
    fun e => .inl ⟨e,rfl⟩⟩

omit [L.Structure M] in
private theorem bitEq {p q : Prop} {a b : M} (e : p ↔ q)
    (h : Bit z o p a) (k : Bit z o q b) : a = b := by
  rcases h with ⟨hp,rfl⟩|⟨hp,rfl⟩ <;> rcases k with ⟨hq,rfl⟩|⟨hq,rfl⟩
  · rfl
  · exact (hq (e.mp hp)).elim
  · exact (hp (e.mpr hq)).elim
  · rfl

/-- Turn countable completeness on internal sequences into countable
additivity of an actual graph on the full internal powerset. -/
theorem indicator_probability (Z : ZF M) (s : Scope w C coin z o Y q)
    (hu : UF Y U) (hc : Complete w Y U) (ind : Indicator z o Y U τ) :
    Probability w o Y τ (fun A => Sub A Y) := by
  have hz := s.2.2.2.1
  have ho := s.2.2.2.2.2.1.1.1.1.pair s.2.2.2.2.2.1.1.2
  have cz : UnitCut w z := ⟨fun p hp => (hz p hp).elim, fun p _ =>
    ⟨fun h => (hz p h).elim, fun ⟨r,h,_⟩ => (hz r h).elim⟩⟩
  refine ⟨⟨⟨?_, ind.1.2⟩, ?_, ?_, ?_⟩, (ind.atOne (s.distinct Z) (fun _ h => h)).mpr hu.2.1⟩
  · intro p hp
    obtain ⟨A,v,hA,hv,hp'⟩ := ind.1.1 p hp
    refine ⟨A,v,hA,?_,hp'⟩
    rcases hv with rfl|rfl
    · exact cz
    · exact ho.2
  · intro A v h hv
    rcases ind.value hv with ⟨ha,_⟩|⟨_,rfl⟩
    · exact (hu.notEmpty ha h).elim
    · exact hz
  · intro A B T a b t dis uni ha hb ht
    have hA := (ind.1.pair ha).1
    have hB := (ind.1.pair hb).1
    by_cases h : A ∈ₘ U
    · have nn : ¬ B ∈ₘ U := fun e => hu.notDisjoint Z h e dis
      have eu : T ∈ₘ U ↔ A ∈ₘ U :=
        hu.unionRight Z hB hA (fun x => (uni x).trans or_comm) nn
      have bz := ind.1.uniq hb ((ind.atZero (s.distinct Z) hB).mpr nn)
      exact .inr (.inl ⟨bz.symm ▸ hz,bitEq eu.symm (ind.value ha) (ind.value ht)⟩)
    · have eu := hu.unionRight Z hA hB uni h
      have az := ind.1.uniq ha ((ind.atZero (s.distinct Z) hA).mpr h)
      exact .inl ⟨az.symm ▸ hz,bitEq eu.symm (ind.value hb) (ind.value ht)⟩
  · intro f hf _ van p _ _
    have fail : ∃ i A, At f i A ∧ ¬ A ∈ₘ U := by
      by_contra bad
      have m : MapOn w U f := by
        refine ⟨?_,hf.2⟩
        intro t ht
        obtain ⟨i,A,hi,_,hop⟩ := hf.1 t ht
        refine ⟨i,A,hi,?_,hop⟩
        exact Classical.byContradiction fun n => bad ⟨i,A,⟨t,ht,hop⟩,n⟩
      apply hu.notEmpty (hc f m z ?_) hz
      intro x
      refine ⟨fun e => (hz x e).elim, fun h => ?_⟩
      obtain ⟨i,A,hi,hx⟩ := van x
      exact (hx (h.2 i A hi)).elim
    obtain ⟨i,A,hf',nn⟩ := fail
    exact ⟨i,A,z,hf',(ind.atZero (s.distinct Z) (hf.pair hf').2).mpr nn,hz p⟩

end IU845
