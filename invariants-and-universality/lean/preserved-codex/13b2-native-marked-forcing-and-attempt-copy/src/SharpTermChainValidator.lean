import SharpTermSupportCount
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

def sharpTermFounded (V : ZFCModel.{0}) (D R : V.obj) : Prop :=
  ∀ A, V.sub A D → (∃ x, V.mem x A) →
    ∃ x, V.mem x A ∧ ∀ y, V.mem y A → ¬ V.atPair R y x

/-- An intrinsic EM well-foundedness receiver: a failure has a real
internal countable descending chain, whose exact combined supports
are internally countable. It suffices to realize terms supported by
each such countable set, not to realize the full arbitrary order type. -/
theorem sharp_term_founded_from_countable_realization {V : ZFCModel.{0}} {D R bnd s : V.obj}
    (supports : V.Map s D (V.power bnd))
    (each : ∀ t, V.mem t D → V.AtMost (V.app s t) V.omega)
    (realize : ∀ B, V.sub B bnd → V.AtMost B V.omega →
      ∃ T h, V.isTrans T ∧
        (∀ x, V.mem x D → V.sub (V.app s x) B → ∃ y, V.mem y T ∧ V.atPair h x y) ∧
        (∀ x y a b, V.mem x D → V.mem y D →
          V.sub (V.app s x) B → V.sub (V.app s y) B →
          V.atPair h x a → V.atPair h y b → V.atPair R y x → V.mem b a)) :
    sharpTermFounded V D R := by
  intro A aD ⟨x,hx⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨L,lr⟩ := V.relate A A (V.env R) (fun w => V.atPair (w 2) (w 1) (w 0)) (by int16410)
  change V.Rel A A L (fun x y => V.atPair R y x) at lr
  obtain ⟨g,mg,go⟩ := select lr (fun i hi => by
    apply Classical.byContradiction
    intro no
    exact bad ⟨i,hi,fun j hj h => no ⟨j,hj,h⟩⟩)
  obtain ⟨f,mf,run⟩ := V.iterate mg hx
  have mD : V.Map f V.omega D :=
    ⟨mf.1,fun n hn => ⟨aD _ (mf.2 _ hn).1,(mf.2 _ hn).2⟩⟩
  obtain ⟨B,hB,ct,exactB⟩ := sharp_term_chain_support_count supports each mD
  obtain ⟨T,h,trans,hit,takes⟩ := realize B hB ct
  have hz (n : V.obj) (hn : V.mem n V.omega) : V.sub (V.app s (V.app f n)) B :=
    fun i h => (exactB i).mpr ⟨n,hn,h⟩
  obtain ⟨S,spec⟩ := V.cut T (push V.omega (push f (V.env h)))
    (fun w => ∃ n u, V.mem n (w 1) ∧ V.atPair (w 2) n u ∧ V.atPair (w 3) u (w 0)) (by int16410)
  change ∀ a, V.mem a S ↔ V.mem a T ∧ ∃ n u, V.mem n V.omega ∧ V.atPair f n u ∧ V.atPair h u a at spec
  have present (n : V.obj) (hn : V.mem n V.omega) :
      ∃ a, V.mem a S ∧ V.atPair h (V.app f n) a := by
    obtain ⟨a,ha,e⟩ := hit _ (mD.2 _ hn).1 (hz _ hn)
    exact ⟨a,(spec _).mpr ⟨ha,n,_,hn,(mf.2 _ hn).2,e⟩,e⟩
  obtain ⟨a,ha,_⟩ := present V.empty V.laws.infinity.1.1
  obtain ⟨v,hv,min⟩ := V.laws.foundation S (nonempty_set ha)
  obtain ⟨_,n,u,hn,fu,hu⟩ := (spec v).mp hv
  have eu := map_at mf fu
  subst u
  have hs := V.laws.infinity.1.2 _ hn
  obtain ⟨w,hw,ew⟩ := present (V.succ n) hs
  have step : V.atPair R (V.app f (V.succ n)) (V.app f n) := by
    rw [V.run_eval mg mf run _ hn]
    exact go _ (mf.2 _ hn).1
  exact min w (takes _ _ _ _ (mD.2 _ hn).1 (mD.2 _ hs).1
    (hz _ hn) (hz _ hs) hu ew step) hw

end IU13B2.Dyadic.InternalTree.Loom
