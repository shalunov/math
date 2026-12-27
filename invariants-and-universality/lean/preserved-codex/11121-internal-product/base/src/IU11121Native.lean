import IU11121Stage
import IU11121Omission
/-! Model-level forcing consequences for §11.12.1. These statements do
not assert the spectra, GCH, existence of the scale, or construction of
the internal fair product. -/
set_option maxHeartbeats 18000000
set_option maxRecDepth 4000
open IU16410 IU16410.ZFCModel IU11121.InternalTree IU11121.Measured
namespace IU11121.Extension
variable {V : ZFCModel.{0}}

theorem native_product [Countable V.obj] {k j x b ν : V.obj}
    (fair : FairProduct V.toSets k j x b ν) :
    ∃ B : ZFCModel.{0}, Countable B.obj ∧
      ∃ E : RandomOver V B k, E.bits = j ∧ E.space = x ∧ E.events = b ∧ E.ν = ν ∧
        ∃ F, B.Map F (E.old j) B.two ∧
          (∀ i v, V.mem i j → V.mem v V.two →
            (B.app F (E.old i) = E.old v ↔
              ∃ D, B.mem (E.old D) E.G ∧ Forcing.BitEvent V.toSets x i v D)) ∧
          ∀ u a e, FiniteSubset V.toSets u j → V.Map a u V.two →
            Cylinder V.toSets x u a e → B.mem (E.old e) E.G →
            ∀ i, V.mem i u → B.app F (E.old i) = E.old (V.app a i) := by
  have pr := fair.2.2.2.1
  obtain ⟨A⟩ := random_code (V := V) pr
  obtain ⟨G,g,_⟩ := Forcing.generate (Forcing.randomOrder V.laws pr)
    (p := x) (full_positive (V := V) pr)
  obtain ⟨F,m,v,ct⟩ := internal_array fair A g
  refine ⟨_,extension_countable A g,randomOver fair A g,rfl,rfl,rfl,rfl,F,m,?_,?_⟩
  · intro i y hi hy
    exact (v i y hi hy).trans (exists_congr fun D => and_congr (in_filter A g D).symm Iff.rfl)
  · intro u a e fin f h he
    exact ct u a e fin f h ((in_filter A g e).mp he)

/-- Reduction starting with ordinary model consistency. Index sets,
coordinates, and witnesses to countability inside the two clauses are
objects of W. Neither a transitive ground nor an aleph-preserving
forcing assumption is used. -/
theorem native_reduction (cons : ConZFC) :
    ∃ W : ZFCModel.{0}, Countable W.obj ∧
      (∀ d Φ N, Nonempty (Presentation (V := W) (InternalTree.order W.toSets d Φ N))) ∧
      (∀ d Φ N p, InternalTree.Condition W.toSets d Φ N p →
        ∃ G, p ∈ G ∧ ∃ g : Forcing.Generic (InternalTree.order W.toSets d Φ N) G,
          ∃ B : ZFCModel.{0}, Countable B.obj ∧ ∃ e : g.Domain ≃ B.obj,
            ∀ u v, g.mem u v ↔ B.mem (e u) (e v)) ∧
      (∀ k j x b ν, FairProduct W.toSets k j x b ν →
        ∃ B : ZFCModel.{0}, Countable B.obj ∧ ∃ E : RandomOver W B k,
          E.bits = j ∧ E.space = x ∧ E.events = b ∧ E.ν = ν ∧
          ∃ F, B.Map F (E.old j) B.two ∧
            ∀ u a e, FiniteSubset W.toSets u j → W.Map a u W.two →
              Cylinder W.toSets x u a e → B.mem (E.old e) E.G →
              ∀ i, W.mem i u → B.app F (E.old i) = E.old (W.app a i)) ∧
      ∀ j x b ν, FairProduct W.toSets W.omegaTwo j x b ν →
        ∀ I F U, W.sub I W.omegaOne → W.Map F I b →
          W.sub U W.omegaTwo → W.AtMost U W.omegaOne →
          ∃ α, W.mem α W.omegaTwo ∧ ¬ W.mem α U ∧
            ∀ r y, W.mem r x → W.Map y W.omega W.two →
              ∃ t, W.mem t x ∧
                (∀ n, W.mem n W.omega → W.app t (W.ordered α n) = W.app y n) ∧
                ∀ i, W.mem i I → (W.mem r (W.app F i) ↔ W.mem t (W.app F i)) := by
  obtain ⟨W,ct,std⟩ := normal_ground cons
  refine ⟨W,ct,tree_code std,?_,?_,?_⟩
  · intro d Φ N p hp
    obtain ⟨A,G,m,g,c,_⟩ := tree_extension std d Φ N p hp
    exact ⟨G,m,g,extension A g,c,Equiv.refl g.Domain,fun _ _ => Iff.rfl⟩
  · intro k j x b ν fair
    obtain ⟨B,c,F,u,v,w,r,f,m,_,h⟩ := native_product (V := W) fair
    exact ⟨B,c,F,u,v,w,r,f,m,h⟩
  · intro j x b ν fair I F U si m used small
    obtain ⟨α,hα,hu,avoid⟩ := omitted_column (V := W) fair si m used small
    refine ⟨α,hα,hu,?_⟩
    intro r y hr hy
    obtain ⟨t,tx,h,e⟩ := set_column (V := W) fair hα hr hy
    exact ⟨t,tx,h,fun i hi => e _ (avoid i hi)⟩

end IU11121.Extension
