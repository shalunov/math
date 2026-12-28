import NativeExtensionality1634
import CohenQuotientReplacement16410

/-! Definability for every finite formula with arbitrary parameters,
and collection of witnesses for definable binary predicates. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
namespace IU1634.Native
open IU16410 (ZFCModel Formula push ordered_inj)
open IU16410.ZFCModel IU11121.Forcing
variable {V : ZFCModel.{0}} {P : Poset V} {X : Type} {C : V.Ctx X}

def Assert (P : Poset V) (s : Nat → V.obj) (φ : Formula) (p : V.obj) :=
  P.valid p ∧ Forces P s φ p

theorem forcesDP (c : Coded V P) (φ : Formula)
    {p : X → V.obj} {s : X → Nat → V.obj} (i : DF C p) (d : ∀ n, DF C (fun t => s t n)) :
    DP C (fun t => Assert P (s t) φ (p t)) := by
  induction φ generalizing X with
  | eq m n =>
    exact (linkDP c i (d m) (d n)).congr fun _ => link_iff c
  | mem m n => exact (validDP c i).both (inNameDP c i (d m) (d n))
  | bot => exact ((validDP c i).both (validDP c i).neg).congr fun _ =>
      ⟨fun h => (h.2 h.1).elim,fun h => (show False from h.2).elim⟩
  | imp a b u v =>
    have h : DP C (fun t => P.valid (p t) ∧ ∀ q, Refines P q (p t) →
        Assert P (s t) a q → ∃ r, Refines P r q ∧ Assert P (s t) b r) := by
      apply DP.both (validDP c i)
      apply DP.every
      apply DP.imp (refinesDP c (DF.here _) i.up)
      apply DP.imp (u (C:=bindC C) (s:=fun t => s t.1) (DF.here _) (fun n => (d n).up))
      apply DP.some
      exact (refinesDP c (DF.here _) (DF.here _).up).both
        (v (C:=bindC (bindC C)) (s:=fun t => s t.1.1) (DF.here _) (fun n => (d n).up.up))
    apply h.congr
    intro t
    constructor
    · rintro ⟨hp,h⟩
      refine ⟨hp,?_⟩
      intro q l e
      obtain ⟨r,k,f⟩ := h q l ⟨l.1,e⟩
      exact ⟨r,k,f.2⟩
    · rintro ⟨hp,h⟩
      refine ⟨hp,fun q l e => ?_⟩
      obtain ⟨r,k,f⟩ := h q l e.2
      exact ⟨r,k,k.1,f⟩
  | all a u =>
    have h : DP C (fun t => P.valid (p t) ∧ ∀ x q, Refines P q (p t) →
        ∃ r, Refines P r q ∧ Assert P (push x (s t)) a r) := by
      apply DP.both (validDP c i)
      apply DP.every
      apply DP.every
      apply DP.imp (refinesDP c (DF.here _) i.up.up)
      apply DP.some
      apply DP.both (refinesDP c (DF.here _) (DF.here _).up)
      apply u (C:=bindC (bindC (bindC C))) (s:=fun t => push t.1.1.2 (s t.1.1.1)) (DF.here _)
      rintro (_|n)
      · exact (DF.here _).up.up
      · exact (d n).up.up.up
    apply h.congr
    intro t
    constructor
    · rintro ⟨hp,h⟩
      refine ⟨hp,?_⟩
      intro x q l
      obtain ⟨r,k,f⟩ := h x q l
      exact ⟨r,k,f.2⟩
    · rintro ⟨hp,h⟩
      refine ⟨hp,fun x q l => ?_⟩
      obtain ⟨r,k,f⟩ := h x q l
      exact ⟨r,k,k.1,f⟩

abbrev Bin (V : ZFCModel.{0}) (R : V.obj → V.obj → Prop) :=
  DP (bindC (bindC (singleC V))) (fun t => R t.1.2 t.2)

theorem pair_name (A B : V.obj) {R : V.obj → V.obj → Prop} (d : Bin V R) :
    ∃ T, ∀ x y, V.atPair T x y ↔ V.mem x A ∧ V.mem y B ∧ R x y := by
  obtain ⟨T,h⟩ := V.defineRel A B R d
  refine ⟨T,fun x y => ?_⟩
  constructor
  · intro e
    obtain ⟨_,_,hx,hy,z⟩ := h.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) z
    exact ⟨hx,hy,(h.2 _ _ hx hy).mp e⟩
  · exact fun ⟨hx,hy,r⟩ => (h.2 _ _ hx hy).mpr r

theorem renamed (V : ZFCModel.{0}) (φ : Formula) (i : Nat → Nat) :
    V.D (fun s => φ.holds V.mem (fun n => s (i n))) := by
  induction φ generalizing i with
  | eq a b => exact D.equal V (i a) (i b)
  | mem a b => exact D.atom V (i a) (i b)
  | bot => exact ⟨.bot,fun _ => Iff.rfl⟩
  | imp p q h k => exact (h i).imp (k i)
  | all p h =>
    simp only [Formula.holds]
    apply D.every
    apply (h (push 0 (fun n => i n+1))).congr
    intro s
    apply Iff.of_eq
    congr 1
    funext n
    cases n <;> rfl

open IU16410.CohenRealization in
theorem collect (A : V.obj) {R : V.obj → V.obj → Prop} (d : Bin V R) :
    ∃ W, ∀ x, V.mem x A → (∃ y, R x y) → ∃ y, V.mem y W ∧ R x y := by
  classical
  obtain ⟨l,h⟩ := d
  obtain ⟨p,e⟩ := h (fun c => l.idxOf c + 2) (push 0 (fun _ => 1))
  let v := fun i : Nat => l[i]?.getD V.empty
  let S : GroundRelation V := fun w x y => p.holds V.mem (push y (push x w))
  have iffS (x y) : S v x y ↔ R x y := by
    apply e ((x,x),y) (push y (push x v))
    refine ⟨?_,?_⟩
    · intro c hc
      change l[l.idxOf c]?.getD _ = c
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hc),List.getElem_idxOf (List.idxOf_lt_length_of_mem hc)]
      rfl
    · rintro (_|(_|_)) <;> rfl
  have sd : InternallyCodedRelation V S := by
    intro ι i j
    apply (renamed V p (push j (push i ι))).congr
    intro s
    apply Iff.of_eq
    unfold S
    congr 1
    funext n
    rcases n with _|(_|_) <;> rfl
  obtain ⟨W,w⟩ := ground_internal_witness_bound (ground_transitive_cover V) sd v A
  refine ⟨W,?_⟩
  rintro x hx ⟨y,k⟩
  obtain ⟨z,hz,h⟩ := w x hx ⟨y,(iffS _ _).mpr k⟩
  exact ⟨z,hz,(iffS _ _).mp h⟩

end IU1634.Native
