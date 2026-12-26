import IU225Joins
open IU16410 IU823FO
noncomputable section
namespace IU225
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {A B : ListCode M} {U d a b F : M.obj}

/-- All functions on the actual orbit carriers, as exact internal graphs. -/
structure Arrow (A B : ListCode M) (F : M.obj) : Prop where
  typed : ∀ a, Rows A a → ∃ b, Rows B b ∧ read M F (orbitOf A a) = orbitOf B b
  exactGraph : ∀ t, M.mem t F ↔ ∃ a, Rows A a ∧
    t = M.ordered (orbitOf A a) (read M F (orbitOf A a))

def Edge (A B : ListCode M) (U d z : M.obj) :=
  ∃ a b, Rows A a ∧ Decodes B U d a b ∧ z = M.ordered (orbitOf A a) (orbitOf B b)

theorem receiver (t : Match A B U d) :
    ∃ F, Arrow A B F ∧ ∀ a b, Rows A a → Decodes B U d a b →
      read M F (orbitOf A a) = orbitOf B b := by
  let S := M.power (arraySpace M)
  obtain ⟨F,h⟩ := sep (M:=M) (pairSpace M S S) (p:=Edge A B U d) (by
    unfold Edge
    repeat' first | with_reducible apply rowsD | with_reducible apply decodesD
                  | with_reducible apply orbitV | wstep)
  have graph (z) : M.mem z F ↔ Edge A B U d z := by
    rw [h]
    refine ⟨And.right,fun e => ⟨?_,e⟩⟩
    obtain ⟨a,b,_,_,rfl⟩ := e
    exact pairMem (orbitMem A a) (orbitMem B b)
  have law (a b) (u : Rows A a) (v : Decodes B U d a b) :
      read M F (orbitOf A a) = orbitOf B b := by
    apply pick_spec (p:=M.atPair F (orbitOf A a))
    · exact (graph _).mpr ⟨a,b,u,v,rfl⟩
    intro z hz
    obtain ⟨r,s,_,k,e⟩ := (graph _).mp hz
    obtain ⟨l,m⟩ := op_inj (M:=M) e
    exact m.trans (descent t (align_of_eq u l) v k).eq.symm
  refine ⟨F,⟨?_,?_⟩,law⟩
  · intro a u
    obtain ⟨b,v⟩ := decode t u
    exact ⟨b,v.rows,law a b u v⟩
  intro z
  rw [graph]
  constructor
  · rintro ⟨a,b,u,v,rfl⟩
    exact ⟨a,u,by rw [law _ _ u v]⟩
  · rintro ⟨a,u,rfl⟩
    obtain ⟨b,v⟩ := decode t u
    exact ⟨a,b,u,v,by rw [law _ _ u v]⟩

theorem normalizedDecode (t : Match A B U d) (u : Rows A a) :
    ∃ b, Exact B b ∧ Decodes B U d a b := by
  obtain ⟨s,v⟩ := decode t u
  obtain ⟨b,r,k⟩ := normalize B s
  exact ⟨b,r,fun i hi => by rw [k _ hi]; exact v i hi⟩

theorem pullOrbit (B : ListCode M) (E : M.obj) :
    ∃ T, ∀ b, Exact B b → Rows B b → (M.mem b T ↔ M.mem (orbitOf B b) E) := by
  obtain ⟨T,h⟩ := sep (M:=M) (arraySpace M) ((orbitV B (V.root M)).mem (V.const E))
  exact ⟨T,fun b e u => (h b).trans (and_iff_right (bounded e u))⟩
end IU225
