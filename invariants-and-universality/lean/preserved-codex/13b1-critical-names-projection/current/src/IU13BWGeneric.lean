import IU13BWRealize

/-! Recover all the forcing decisions, including failures of universal
formulas, from the same ground dense-set tests. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}

variable {Q : IU11121.Forcing.Order M.toSets} (C : Presentation Q) {W : Set M.obj}

include C in
theorem decisions (w : ∀ p ∈ W, Q.valid p)
    (dec : ∀ d, ∃ p ∈ W, DecidesAt Q (fun x => M.mem x d) p)
    (s : ℕ → M.obj) (a : Formula) :
    (∃ p ∈ W, DecidesAt Q (Forces Q s a) p) ∧
    (∃ p ∈ W, DecidesAt Q (Bad Q s a) p) := by
  have via (U : M.obj → Prop) (X : M.obj)
      (u : ∀ p, Q.valid p → (M.mem p X ↔ U p)) : ∃ p ∈ W, DecidesAt Q U p := by
    obtain ⟨p,h,hp|hp⟩ := dec X
    · exact ⟨_,h,.inl ((u _ (w _ h)).mp hp)⟩
    · exact ⟨_,h,.inr fun q l e => hp _ l ((u _ l.1).mpr e)⟩
  constructor
  · obtain ⟨X,t⟩ := M.cut C.carrier (push C.edges s) _ (dInterpret M a 1 0 (fun i => i+2))
    change ∀ p, M.mem p X ↔ M.mem p C.carrier ∧ Interpret M C.edges s a p at t
    exact via _ X fun p v => by rw [t,C.valid,and_iff_right v,interpret_iff C a s v]
  · have d : M.D (fun e => ∃ x, ∀ q, M.atPair (e 1) q (e 0) →
        ¬ Interpret M (e 1) (push x (fun i => e (i+2))) a q) := by
      apply ZFCModel.D.some
      apply ZFCModel.D.every
      exact (ZFCModel.D.atPair M 3 0 2).imp (dPush M a 3 0 1 (fun i => i+4)).neg
    obtain ⟨X,t⟩ := M.cut C.carrier (push C.edges s) _ d
    change ∀ p, M.mem p X ↔ M.mem p C.carrier ∧ ∃ x, ∀ q, M.atPair C.edges q p →
      ¬ Interpret M C.edges (push x s) a q at t
    apply via _ X
    intro p v
    rw [t,C.valid,and_iff_right v]
    simp only [C.edge,Bad,Misses]
    exact exists_congr fun x => forall_congr' fun q => imp_congr_right fun l =>
      not_congr (interpret_iff C _ _ l.1)

def trace (M : ZFCModel.{0}) (G : Set M.obj) (f : M.obj) :=
  {i | ∃ p ∈ G, M.app f p = i}

theorem trace_present (d : LabelOrder A b f D R) (inj : M.InjOn f A.carrier) :
    ∃ Q : IU11121.Forcing.Order M.toSets, ∃ C : Presentation Q,
      C.carrier = D ∧ C.edges = R := by
  let Q : IU11121.Forcing.Order M.toSets := {
    valid := fun i => M.mem i D
    below := M.atPair R
    refl := by
      intro i h
      obtain ⟨p,u,rfl⟩ := (d.1 _).mp h
      exact (d.refines A inj u u).mpr (self u)
    trans := by
      intro i k l hi hk hl
      obtain ⟨p,u,rfl⟩ := (d.1 _).mp hi
      obtain ⟨q,v,rfl⟩ := (d.1 _).mp hk
      obtain ⟨r,w,rfl⟩ := (d.1 _).mp hl
      intro s t
      exact (d.refines A inj u w).mpr (((d.refines A inj u v).mp s).trans
        ((d.refines A inj v w).mp t)) }
  refine ⟨Q,⟨D,R,fun _ => Iff.rfl,?_⟩,rfl,rfl⟩
  intro i k
  refine ⟨fun h => ?_,fun h => h.2.2⟩
  obtain ⟨p,q,l,e,u⟩ := (d.2.2.2 i k).mp h
  exact ⟨(d.1 _).mpr ⟨p,l.1,e⟩,(d.1 _).mpr ⟨q,l.2.1,u⟩,h⟩

end IU13B1.SmallNames
