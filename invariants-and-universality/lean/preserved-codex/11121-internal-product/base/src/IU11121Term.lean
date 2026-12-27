import IU11121TreeBounds
/-! Definability of the terms used in the original internal tree
definitions over a model with the standard default for application. -/
set_option maxHeartbeats 18000000
set_option maxRecDepth 4000
open IU16410 IU16410.ZFCModel IU11121.InternalTree IU11121.Measured
namespace IU11121.Extension
variable {V : ZFCModel.{0}}

def Term (V : ZFCModel.{0}) (f : (Nat → V.obj) → V.obj) :=
  ∀ d i : Nat, V.D (fun s => s i = f (fun m => s (m+d)))

theorem tIndex (V : ZFCModel.{0}) (j : Nat) : Term V (fun s => s j) :=
  fun d i => D.equal V i (j+d)

theorem tEmpty (V : ZFCModel.{0}) : Term V (fun _ => V.empty) := by
  intro _ i
  have h : V.D (fun s => ∀ x, ¬V.mem x (s i)) := by int16410
  exact h.congr fun _ => ⟨fun no => V.laws.ext _ _ (fun x =>
    iff_of_false (no x) (V.laws.empty_spec x)), fun e => e.symm ▸ V.laws.empty_spec⟩

theorem dInd (V : ZFCModel.{0}) (i : Nat) :
    V.D (fun s => V.inductiveSet (s i)) := by
  have h : V.D (fun s => (∃ a, (∀ z, ¬ V.mem z a) ∧ V.mem a (s i)) ∧
      ∀ x y, V.mem x (s i) → y = V.succ x → V.mem y (s i)) := by sets16410
  apply h.congr
  intro s
  constructor
  · rintro ⟨⟨a,ha,ma⟩,step⟩
    have e := V.laws.ext a V.empty fun z => iff_of_false (ha z) (V.laws.empty_spec z)
    exact ⟨e ▸ ma,fun x hx => step x _ hx rfl⟩
  · exact fun h => ⟨⟨_,V.laws.empty_spec,h.1⟩,fun x _ hx e => e.symm ▸ h.2 x hx⟩

theorem tOmega (V : ZFCModel.{0}) : Term V (fun _ => V.omega) := by
  intro _ i
  have h : V.D (fun s => V.inductiveSet (s i) ∧ ∀ z, V.inductiveSet z → V.sub (s i) z) :=
    (dInd V i).both (D.every ((dInd V 0).imp (D.sub V (i+1) 0)))
  apply h.congr
  intro s
  exact ⟨fun h => V.laws.ext _ _ fun z =>
    ⟨h.2 _ V.laws.infinity.1 z,V.laws.infinity.2 _ h.1 z⟩,fun e => e.symm ▸ V.laws.infinity⟩

theorem dDefault (std : StandardApp V) (i f x : Nat) :
    V.D (fun s => s i = V.app (s f) (s x)) := by
  have h : V.D (fun s =>
    (V.atPair (s f) (s x) (s i) ∧ ∀ z, V.atPair (s f) (s x) z → z = s i) ∨
    ((∀ z, ¬ V.mem z (s i)) ∧ ¬ ∃! y, V.atPair (s f) (s x) y)) := by
    unfold ExistsUnique
    int16410
  apply h.congr
  intro s
  constructor
  · rintro (a|⟨m,n⟩)
    · exact (V.laws.application _ _ _ a.1 a.2).symm
    exact (V.laws.ext _ _ fun z => iff_of_false (m z) (V.laws.empty_spec z)).trans
      (std _ _ n).symm
  · intro e
    by_cases h : ∃! y, V.atPair (s f) (s x) y
    · obtain ⟨y,hy,u⟩ := h
      exact .inl ((e.trans (V.laws.application _ _ _ hy u)).symm ▸ And.intro hy u)
    · exact .inr ⟨fun z => (e.trans (std _ _ h)).symm ▸ V.laws.empty_spec z,h⟩

theorem tApp (std : StandardApp V) {t0 t1 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) :
    Term V (fun e => V.app (t0 e) (t1 e)) := by
  intro d y
  have z : V.D (fun e => ∃ x0, x0 = t0 (fun m => e (m+d)) ∧ ∃ x1, x1 = t1 (fun m => e (m+d)) ∧ e y = V.app x0 x1) := by
    apply D.some
    apply D.both (h0 (d+1) 0)
    apply D.some
    apply D.both (h1 (d+2) 0)
    exact dDefault std (y+2) 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]


theorem tSucc {t0 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) :
    Term V (fun e => V.succ (t0 e)) := by
  intro d y
  have z : V.D (fun e => ∃ x0, x0 = t0 (fun m => e (m+d)) ∧ e y = V.succ x0) := by
    apply D.some
    apply D.both (h0 (d+1) 0)
    exact D.succEq V (y+1) 0
  exact z.congr fun _ => by simp only [exists_eq_left]


theorem tOrdered {t0 t1 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) :
    Term V (fun e => V.ordered (t0 e) (t1 e)) := by
  intro d y
  have z : V.D (fun e => ∃ x0, x0 = t0 (fun m => e (m+d)) ∧ ∃ x1, x1 = t1 (fun m => e (m+d)) ∧ e y = V.ordered x0 x1) := by
    apply D.some
    apply D.both (h0 (d+1) 0)
    apply D.some
    apply D.both (h1 (d+2) 0)
    exact D.orderedEq V (y+2) 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]


theorem tNumeral (V : ZFCModel.{0}) (n : Nat) : Term V (fun _ => numeral V.toSets n) := by
  induction n with
  | zero => exact tEmpty V
  | succ n ih => exact tSucc ih

theorem tArity (std : StandardApp V) (d : Kind) {s t : (Nat → V.obj) → V.obj}
    (hs : Term V s) (ht : Term V t) :
    Term V (fun e => arity V.toSets d (s e) (t e)) := by
  cases d
  · exact tApp std hs ht
  · exact tSucc (tEmpty V)

end IU11121.Extension
