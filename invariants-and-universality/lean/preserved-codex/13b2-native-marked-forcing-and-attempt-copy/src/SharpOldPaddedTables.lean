import SharpOldScopedTags
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

private theorem unwrap_def (V : ZFCModel.{0}) (b t i j : Nat) :
    V.D (fun s => V.mem (V.ordered (s t) (V.ordered (s i) (s j))) (s b)) := by
  have h : V.D (fun s => ∃ z p, z = V.ordered (s i) (s j) ∧
      p = V.ordered (s t) z ∧ V.mem p (s b)) := by
    apply D.some
    apply D.some
    apply D.both
    · apply D.orderedEq
    apply D.both
    · apply D.orderedEq
    apply D.atom
  exact D.congr h fun s => ⟨fun ⟨_,_,rfl,rfl,v⟩ => v,fun v => ⟨_,_,rfl,rfl,v⟩⟩

def sharpRecoveredTag (V : ZFCModel.{0}) (C B tag i j : V.obj) : Prop :=
  V.mem i C ∧ V.mem (V.ordered tag (V.ordered i j)) B

/-- From one old set of recovered tagged data, construct actual total
old tag tables; all ignored nodes have an empty active mask. -/
theorem sharp_old_padded_tables (B C P : V.obj) (p : V.Product V.omega V.omega P) :
    ∃ e, V.Map e V.omega (V.power P) ∧
      ∀ tag i j, V.mem tag V.omega → V.mem i V.omega → V.mem j V.omega →
        (sharpTagAt V e tag i j ↔ sharpRecoveredTag V C B tag i j) := by
  let Row (tag A : V.obj) := ∀ i j, V.mem i V.omega → V.mem j V.omega →
    (V.atPair A i j ↔ sharpRecoveredTag V C B tag i j)
  obtain ⟨e,rel⟩ := V.relate V.omega (V.power P) (push V.omega (push C (V.env B)))
    (fun s => ∀ i j, V.mem i (s 2) → V.mem j (s 2) →
      (V.atPair (s 1) i j ↔ sharpRecoveredTag V (s 3) (s 4) (s 0) i j))
    (by
      unfold sharpRecoveredTag
      repeat first
        | apply unwrap_def
        | apply D.atom
        | apply D.atPair
        | apply D.every
        | apply D.imp
        | apply D.iff
        | apply D.both)
  change V.Rel V.omega (V.power P) e Row at rel
  obtain ⟨em,rd⟩ := rel.map (fun tag htag => by
    obtain ⟨A,hA⟩ := V.cut P (push C (push B (V.env tag)))
      (fun s => ∃ i j, s 0 = V.ordered i j ∧ sharpRecoveredTag V (s 1) (s 2) (s 3) i j)
      (by
        unfold sharpRecoveredTag
        repeat first
          | apply unwrap_def
          | apply D.some
          | apply D.orderedEq
          | apply D.atom
          | apply D.both)
    have sub : V.sub A P := fun x hx => ((hA x).mp hx).1
    have read : Row tag A := by
      intro i j hi hj
      change V.mem (V.ordered i j) A ↔ sharpRecoveredTag V C B tag i j
      rw [hA]
      constructor
      · rintro ⟨_,i',j',eq,val⟩
        obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
        exact val
      · exact fun val => ⟨(p _).mpr ⟨i,j,hi,hj,rfl⟩,i,j,rfl,val⟩
    refine ⟨A,(V.laws.power_spec _ _).mpr sub,read,?_⟩
    intro A' a' read'
    apply V.laws.ext
    intro x
    constructor
    · intro hx
      obtain ⟨i,j,hi,hj,rfl⟩ := (p x).mp ((V.laws.power_spec _ _).mp a' _ hx)
      exact (read _ _ hi hj).mpr ((read' _ _ hi hj).mp hx)
    · intro hx
      obtain ⟨i,j,hi,hj,rfl⟩ := (p x).mp (sub _ hx)
      exact (read' _ _ hi hj).mpr ((read _ _ hi hj).mp hx))
  refine ⟨e,em,?_⟩
  intro tag i j ht hi hj
  constructor
  · rintro ⟨A,hA,r⟩
    rw [← map_at em hA] at r
    exact (rd tag ht i j hi hj).mp r
  · intro val
    exact ⟨_,(em.2 _ ht).2,(rd tag ht i j hi hj).mpr val⟩

end IU13B2.Dyadic.InternalTree.Loom
