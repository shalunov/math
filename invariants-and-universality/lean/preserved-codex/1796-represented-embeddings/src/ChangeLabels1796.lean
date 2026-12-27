import QuotientRows1796

/-! Normalize arbitrary rational presentations. The onto map from the
formal span is actual evaluation. Both relabellings preserve named streams. -/
noncomputable section
namespace IU1796.Selector
open Filter Topology IU1794.Extension FixedCardinal.SectionHost UniformSpace
universe u v
variable {M : Hull.{u}} {G : Generic M C.{u}} {h : Closed M}
  {D : Type v} [NormedAddCommGroup D] [NormedSpace ℚ D]

def total (h : Closed M) (P : IU1796.Presentation G Label.{u} D) : carrier h →ₗ[ℚ] D :=
  (lin P).comp (carrier h).subtype

theorem gen_eq (h : Closed M) (P : IU1796.Presentation G Label.{u} D)
    (i : Trace M Label.{u}) : total h P (labels h (gen h i)) = P.d i := by
  rw [gen,Equiv.apply_symm_apply]
  exact (single P i 1).trans (one_smul _ _)

theorem gen_code :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ h : Closed M, Encodes G (gen h) := by
  let v (i j : Label.{u}) : C.{u} := Ground (addr.symm (basis i) = j) C
  have t (i j : Label.{u}) := truth_ground (B := C.{u}) (addr.symm (basis i) = j)
  unfold Truth at t
  filter_upwards [has v,diagonalS fun i => diagonalS (t i)] with M o e G h
  refine ⟨v,o,fun i j => ?_⟩
  rw [← Subtype.val_inj]
  exact e _ i.property _ j.property G

theorem stream_map :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ b, Encodes G b →
    ∀ r, NamedStream G r → NamedStream G (b ∘ r) := by
  let v (g : Label.{u} → Label.{u} → C.{u}) (f : Stream Label.{u} C.{u}) (n : ℕ) (i) :=
    ⨆ j, f n j ⊓ g j i
  have t (g : Label.{u} → Label.{u} → C.{u}) (f : Stream Label.{u} C.{u}) (n : ℕ) (i) :=
    Truth.someS fun j => (Truth.atom (f n j)).and (Truth.atom (g j i))
  unfold Truth at t
  filter_upwards [stream_iff (B := C.{u}) Label.{u},diagonalS fun g => diagonalS fun f =>
    (has (v g f)).and (countably fun n => diagonalS (t g f n))] with M l m G b hb r hr
  obtain ⟨g,hg,s⟩ := hb
  obtain ⟨f,hf,z⟩ := (l G r).mpr hr
  obtain ⟨k,e⟩ := m _ hg _ hf
  refine (l G _).mp ⟨_,k,fun n i => (e n _ i.property G).trans ?_⟩
  constructor
  · rintro ⟨j,hj,a,d⟩
    rw [Function.comp_apply,(z n ⟨j,hj⟩).mp a]
    exact (s _ i).mp d
  · intro e'
    exact ⟨_,(r n).property,(z n (r n)).mpr rfl,(s (r n) i).mpr e'⟩

theorem measured :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ h : Closed M, ∀ (D : Type v)
      [NormedAddCommGroup D] [NormedSpace ℚ D] (P : IU1796.Presentation G Label.{u} D),
    ∃ a : Row.{u}, Has M a ∧ Form h G a (total h P) := by
  let v (g : Label.{u} → Label.{u} → C.{u}) (f : Label.{u} → Cut.{u}) : Row.{u} :=
    fun x q => ⨆ j, g (addr.symm x) j ⊓ f j q
  have t (g : Label.{u} → Label.{u} → C.{u}) (f : Label.{u} → Cut.{u}) (x : Vec.{u}) (q) :=
    Truth.someS fun j => (Truth.atom (g (addr.symm x) j)).and (Truth.atom (f j q))
  unfold Truth at t
  filter_upwards [evaluator.{u,v},diagonalS fun g => diagonalS fun f =>
    (has (v g f)).and (diagonalS fun x => countably (t g f x))]
    with M ev m G h D _ _ P
  obtain ⟨b,⟨g,hg,s⟩,e⟩ := ev G D P
  obtain ⟨f,hf,z⟩ := P.norm_code
  obtain ⟨k,r⟩ := m _ hg _ hf
  refine ⟨_,k,fun y => ?_,fun x q => (r _ x.property q G).trans ?_⟩
  · obtain ⟨i,rfl⟩ := P.onto y
    exact ⟨_,gen_eq h P i⟩
  let i := (labels h).symm x
  have d : P.d (b i) = total h P x := by
    rw [e]
    change lin P (addr (addr.symm x.val)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  rw [← d,← z]
  constructor
  · rintro ⟨j,hj,a,c⟩
    rw [(s i ⟨j,hj⟩).mp a]
    exact c
  · exact fun g' => ⟨_,(b i).property,(s i (b i)).mpr rfl,g'⟩

attribute [local instance] realSpace restricted codedSpace

theorem normalize :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ h : Closed M, ∀ (D : Type v)
      [NormedAddCommGroup D] [NormedSpace ℚ D] (P Q : IU1796.Presentation G Label.{u} D)
      (F : Subfield ℝ) (S : Submodule F (Completion D)),
      (∀ i, Q.d i = total h P (labels h i)) → Completes P S → Completes Q S := by
  filter_upwards [evaluator.{u,v},gen_code.{u},stream_map.{u},stream_iff (B := C.{u}) Label.{u},
    named_complete.{u,v} (B := C.{u}) Label.{u}]
    with M ev gc sm si cm G h D _ _ P Q F S eq s
  obtain ⟨b,hb,e⟩ := ev G D P
  obtain ⟨hd,_⟩ := s.2.1
  apply cm G D Q F S _ hd
  intro x
  rw [s.1]
  constructor
  · rintro ⟨r,hr,t⟩
    refine ⟨_,(si G _).mpr (sm G _ (gc G h) _ hr),?_⟩
    have g (i) : Q.d (gen h i) = P.d i := (eq _).trans (gen_eq h P i)
    simpa only [Function.comp_def,IU1796.Presentation.atLabel,g] using t
  · rintro ⟨r,hr,t⟩
    refine ⟨_,sm G _ hb _ ((si G _).mp hr),?_⟩
    have g (i) : P.d (b i) = Q.d i := (e i).trans (eq i).symm
    simpa only [Function.comp_def,IU1796.Presentation.atLabel,g] using t

end IU1796.Selector
