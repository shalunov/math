import IU4103Table
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]

/-- Output of the corollary on the unchanged membership interpretation. -/
def simultaneous (Q a θ R : V) :=
  ∃ K, legal Q a θ R K ∧ ∀ U, sub U θ → ∃ d,
    cost Q a θ R U d ∧ (∀ e, cost Q a θ R U e → le d e) ∧
    ∀ A, cls (row Q a) (meet K U) A → emb (el A) (row Q d)

/-- Exact target type only. No constant claiming its proof is introduced. -/
def target (V : Type u) [Membership V V] : Prop :=
  ZF V → ∀ w : V, omega w → AD w →
    ∀ a : V, ord a → ¬ void a → emb (el a) (el w) →
    ∀ L : V, ladder w a L → ∀ C E Q : V, tower w a L C E Q →
    ∀ θ R : V, ord θ → rules R θ →
      (countablyManyNoMaxTargets w Q a R ∨
        (emb (el θ) (el w) ∧ wellOrderable R)) → simultaneous Q a θ R

theorem zeroStage (H : ZF V) {w a L C E Q θ R z : V}
    (ha : ord a) (ht : tower w a L C E Q) (hr : rules R θ) (hz : void z) :
    ∃ j, adm Q a θ R j ∧ (∀ S, sup j S z) ∧ (∀ D, obeysCaps D j) := by
  have l : le z a := (compareOrd H (x := z) ⟨fun _ k => (hz _ k).elim,
    fun _ k => (hz _ k).elim⟩ ha).elim id (fun h => (hz _ h).elim)
  obtain ⟨j,g,e⟩ := makeGraph (A := el θ) (B := fun i => le i a) H ⟨θ,fun _ => Iff.rfl⟩
    (fun _ y => y = z) (ex (both (pairF 1 2 0) (.eq 0 3))) (fun _ => z)
    (by intros; simp only [exS,andS,pairS,sat,push])
    (fun _ _ _ h => h.symm ▸ l) (fun _ _ => ⟨z,fun _ => Iff.rfl⟩)
  have es (S : V) : sup j S z := by
    intro x
    refine ⟨fun k => (hz _ k).elim,?_⟩
    rintro ⟨i,v,_,iv,xv⟩
    exact ((e i v).mp iv).2 ▸ xv
  have tt : tail z z z := by
    exact ⟨⟨fun _ k => (hz _ k).elim,fun _ k => (hz _ k).elim⟩,z,
      ⟨fun _ k => (hz _ k).elim,fun _ k => (hz _ k).elim⟩,fun _ k => (hz _ k).elim,
      fun _ _ _ _ ⟨p,hp,_⟩ => (hz p hp).elim⟩
  have q (x : V) : row Q z x ↔ void x := by
    rw [(ht.2.2.2 z l).2.2 x]
    exact ⟨fun h => h.elim And.right (fun b => (b.1 hz).elim),fun h => .inl ⟨hz,h⟩⟩
  refine ⟨j,⟨g,?_⟩,es,?_⟩
  · intro p S T Z hp r
    obtain ⟨d,hd,_⟩ := H.2.1 Z (ruleData hr hp r).2.2
    refine ⟨z,z,z,es S,es T,tt,singletonEmb (c := z) (d := d) H ?_ ((q z).mpr hz) hd⟩
    intro x hx
    exact ext H fun y => ⟨fun h => (((q x).mp hx) y h).elim,fun h => (hz y h).elim⟩
  · intro D S c _ i v _ iv x xv
    exact (hz x (((e i v).mp iv).2 ▸ xv)).elim

/-- Last step of the proof with two independent mathematical inputs shown
explicitly: endpoints reached by a particular internal vector, and
the forward interval analysis on a particular internal prefix family. -/
theorem upperFromCoverage (H : ZF V) {w a L C E Q θ R j P : V}
    (ha : ord a) (ht : tower w a L C E Q) (r : rules R θ)
    (G : PrefixGeometry Q a P) (hj : adm Q a θ R j) (hc : covers Q a θ R j) :
    simultaneous Q a θ R := by
  obtain ⟨K,k,f⟩ := fixedVectorUpperOfGeometry H ha ht r G hj
  refine ⟨K,k,?_⟩
  intro U hU
  obtain ⟨u,s,_⟩ := supExists H ha hj.1 U
  obtain ⟨d,l⟩ := tailExists H u ha
  obtain ⟨e,m⟩ := leastCost H ha hj hc hU s l
  exact ⟨d,e,m,f U hU u d s l⟩
end IU4103
