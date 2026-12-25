import IUGregoryWFInitialPhysicalInclusion
import IUGregoryActualGammaNativeOperations
import IUGregoryActualTypedOriginalReadback
import IUGregoryActualBoundedTypedConnectiveTruth
import IUGregoryActualOriginalMarkedFragmentPhysicalReader

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment

/-- These are tests on an external countable table. No field says
that any raw syntax is well founded, and no checked node is assumed
to have a true semantic row. Width is part of the row key. -/
structure RawCountableTarskiRead {D : Type} (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) (R : RelationTape D) where
  ready : ℕ→ℕ→Prop
  value : ∀ n,ℕ→(Fin n→D)→Prop
  atom : ∀ {n k x l} {a : Fin k→Fin n},TypedRawAtomTape (E:=E) nums x (nums 0) l a →
    ready n x ∧ ∀ t,value n x t ↔ addressEqualityTape nums R k l (t∘a)
  neg : ∀ {n x y},ModelsSetPair (rawMem E) x (nums 1) y → ready n y →
    ready n x ∧ ∀ t,value n x t ↔ ¬value n y t
  ex : ∀ {n x y},ModelsSetPair (rawMem E) x (nums 2) y → ready (n+1) y →
    ready n x ∧ ∀ t,value n x t ↔ ∃ a,value (n+1) y (Fin.snoc t a)
  all : ∀ {n x c},ModelsSetPair (rawMem E) x (nums 3) c →
    (∀ y,rawMem E y c → ready n y) →
    ready n x ∧ ∀ t,value n x t ↔ ∀ y,rawMem E y c→value n y t

namespace RawCountableTarskiRead

/-- The closed table's local tests already make every actual
well-founded typed root correct, after the actual readdressing.
The two sets of conjunct addresses have the same complete coverage:
surjectivity is used only on actual members of that physical set. -/
theorem well_founded_typed_correct
    {D : Type} {E' E : ℕ→ℕ→Bool} {new old : ℕ→ℕ} {B : RawBank}
    (F : RawMembershipInitialEmbedding E' E) (hN : ∀ n,F.put (new n)=old n)
    (A : ActualGammaEnvironment E' new B) (R : RelationTape D)
    (T : RawCountableTarskiRead E old R)
    {base depth p : ℕ} (h : TypedDirectSetCode (E:=E') new (new 0) (new 1) (new 2) (new 3) base depth p) :
    T.ready (base+depth) (F.put p) ∧ ∀ t,
      T.value (base+depth) (F.put p) t ↔
        DirectSetTruth (E:=E') new (new 0) (new 1) (new 2) (new 3) base
          (addressEqualityTape new R) depth p t true := by
  let H := A.native.basis.standard
  let I := addressEqualityTape new R
  induction h with
  | @atomNode d x k l args hAtom =>
    have oldAtom : TypedRawAtomTape (E:=E) old (F.put x) (old 0) (F.put l) args := by
      simpa only [hN] using F.lift_atom hN hAtom
    have hh := T.atom oldAtom
    refine ⟨hh.1,fun t=>?_⟩
    exact (hh.2 t).trans ((F.same_addressed_relation R hN H.nat_injective (t∘args)).symm.trans
      (OriginalPhysicalTrue.atom_exact (base:=base) (d:=d) H A.tags A.negTag A.binderTag A.neg_ne_binder hAtom I t).symm)
  | @negNode d x y hPair child ih =>
    have hP : ModelsSetPair (rawMem E) (F.put x) (old 1) (F.put y) := by
      simpa only [hN] using F.lift_pair hPair
    have hh := T.neg hP ih.1
    refine ⟨hh.1,fun t=>?_⟩
    exact (hh.2 t).trans ((not_congr (ih.2 t)).trans
      (OriginalPhysicalTrue.neg_exact H A.parser A.tags A.negTag A.binderTag A.neg_ne_binder hPair child I t).symm)
  | @binderNode d x y hPair child ih =>
    have hP : ModelsSetPair (rawMem E) (F.put x) (old 2) (F.put y) := by
      simpa only [hN] using F.lift_pair hPair
    have ready : T.ready (base+d+1) (F.put y) := by
      simpa only [Nat.add_assoc] using ih.1
    have hh := T.ex hP ready
    refine ⟨hh.1,fun t=>?_⟩
    have e : (∃ a,T.value (base+d+1) (F.put y) (Fin.snoc t a)) ↔
        ∃ a,DirectSetTruth (E:=E') new (new 0) (new 1) (new 2) (new 3) base I (d+1) y
          (Fin.snoc t a) true := by
      apply exists_congr
      intro a
      exact ih.2 (Fin.snoc t a)
    exact (hh.2 t).trans (e.trans
      (OriginalPhysicalTrue.binder_exact H A.parser A.tags A.negTag A.binderTag A.neg_ne_binder hPair child I t).symm)
  | @allNode d x C hPair child ih =>
    have hP : ModelsSetPair (rawMem E) (F.put x) (old 3) (F.put C) := by
      simpa only [hN] using F.lift_pair hPair
    have ready (y : ℕ) (hy : rawMem E y (F.put C)) : T.ready (base+d) y := by
      obtain ⟨c,rfl⟩ := F.down y C hy
      exact (ih c ((F.mem_iff c C).mpr hy)).1
    have hh := T.all hP ready
    refine ⟨hh.1,fun t=>?_⟩
    change T.value (base+d) (F.put x) t ↔ OriginalPhysicalTrue (E:=E') new base I d x t
    rw [hh.2 t,OriginalPhysicalTrue.conjunction_exact H A.parser A.tags A.negTag A.binderTag A.neg_ne_binder hPair child I t]
    constructor
    · intro all c hc
      exact ((ih c hc).2 t).mp (all (F.put c) ((F.mem_iff c C).mp hc))
    · intro all y hy
      obtain ⟨c,rfl⟩ := F.down y C hy
      have hc := (F.mem_iff c C).mpr hy
      exact ((ih c hc).2 t).mpr (all c hc)

/-- Every elementarity row in the actual normalized marked fragment
is one such physical root, including the literal realizations of the
four canonical equality support rows. -/
theorem agrees_on_original_fragment
    {X Y : Type} {E' E : ℕ→ℕ→Bool} {new old : ℕ→ℕ} {B : RawBank}
    (F : RawMembershipInitialEmbedding E' E) (hN : ∀ n,F.put (new n)=old n)
    (A : ActualGammaEnvironment E' new B)
    (R : RelationTape X) (S : RelationTape Y)
    (L : RawCountableTarskiRead E old R) (U : RawCountableTarskiRead E old S) (f : X→Y)
    (agrees : ∀ n p, L.ready n p → U.ready n p → ∀ t,L.value n p t ↔ U.value n p (f∘t)) :
    ∀ n (p : Formula n),p∈A.P.formulas n → ∀ t,p.realize R t ↔ p.realize S (f∘t) := by
  intro n p hp t
  let H := A.native.basis.standard
  obtain ⟨W⟩ := ActualMarkedFormulaRead.of_actual_original_member.{0} H A.wf A.parser
    A.tags A.negTag A.binderTag A.neg_ne_binder A.native.basis.pair A.native.basis.ins hp
  have goodL := L.well_founded_typed_correct F hN A R W.typed
  have goodU := U.well_founded_typed_correct F hN A S W.typed
  have src (Q : Type) (T : RelationTape Q) (s : Fin n→Q) :
      DirectSetTruth (E:=E') new (new 0) (new 1) (new 2) (new 3) n
        (addressEqualityTape new T) 0 W.root s true ↔ p.realize T s := by
    have id : ∀ v : Fin 2→Q,addressEqualityTape new T 2 (new 0) v ↔ v 0=v 1 :=
      fun v=>addressEqualityTape_at new H.nat_injective T 0 v
    have eq : originalAddressTape new (addressEqualityTape new T)=T := by
      funext k l u
      exact propext (addressEqualityTape_at new H.nat_injective T (l+1) u)
    have h := W.truth Q (addressEqualityTape new T) id s
    change _ ↔ p.realize (originalAddressTape new (addressEqualityTape new T)) s at h
    exact h.trans (Iff.of_eq (congrArg (fun K : RelationTape Q=>p.realize K s) eq))
  calc
    p.realize R t ↔ L.value n (F.put W.root) t := ((goodL.2 t).trans (src X R t)).symm
    _ ↔ U.value n (F.put W.root) (f∘t) := agrees n _ goodL.1 goodU.1 t
    _ ↔ p.realize S (f∘t) := (goodU.2 (f∘t)).trans (src Y S (f∘t))

end RawCountableTarskiRead
end InvariantsUniversality.GregoryFragment
