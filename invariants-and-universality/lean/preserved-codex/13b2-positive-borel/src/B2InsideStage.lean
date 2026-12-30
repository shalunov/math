import B2InsideEquation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

variable {I : V.obj → Prop} {p U W F Z G i j : V.obj}
variable {P Q : (Nat → V.obj) → Prop} {R : (Nat → V.obj) → V.obj → Prop}

variable {A D c E n R₀ : V.obj} {N : SharpTruthFrame V U A}

variable {L : Lexicon V}

def tableStage (L : Lexicon V) (A U E T n : V.obj) :=
  ∀ c, V.mem c L.C → ∀ i, V.mem i n → V.atPair L.K c i →
    ∀ a, V.mem a E → (V.atPair T c a ↔ stepRow L A U E T c a)

def tableAgreement (L : Lexicon V) (E T R n : V.obj) :=
  ∀ c, V.mem c L.C → ∀ i, V.mem i n → V.atPair L.K c i →
    ∀ a, V.mem a E → (V.atPair T c a ↔ V.atPair R c a)

theorem stepRow.change {Z' : V.obj} (k : V.mem c L.C)
    (l : tableAgreement L E Z Z' (V.app L.K c)) (m : V.mem a E) :
    stepRow L A U E Z c a ↔ stepRow L A U E Z' c a := by
  have r (d) (p : V.atPair L.l c d ∨ V.atPair L.r c d ∨ V.atPair L.b c d) :=
    l d (L.less _ _ k p).1 _ (L.less _ _ k p).2 (L.rank.2 _ (L.less _ _ k p).1).2
  unfold stepRow
  refine or_congr Iff.rfl (or_congr ?_ (and_congr Iff.rfl ?_))
  · refine exists_congr fun d => and_congr_right fun _ => exists_congr fun e =>
      and_congr_right fun _ => and_congr_right fun u => and_congr_right fun v => ?_
    exact imp_congr (r _ (.inl u) _ m) (r _ (.inr (.inl v)) _ m)
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun b =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun w => forall_congr' fun _ => r _ (.inr (.inr b)) _ w

theorem subFrame.sufficient (h : subFrame N I L E)
    (l : tableAgreement L E T N.S (V.app L.K c)) (hc : V.mem c L.C) (ha : V.mem a E) :
    stepRow L A U E T c a ↔ V.atPair N.S c a :=
  (stepRow.change hc l ha).trans (h.equation hc ha).symm

theorem tableAgreement.restrict {R : V.obj} (d : tableAgreement L E T R n) (m : V.sub x n) :
    tableAgreement L E T R x :=
  fun _ k _ t => d _ k _ (m _ t)

theorem tableAgreement.stage (h : subFrame N I L E) (o : V.Ordinal n)
    (l : tableAgreement L E T N.S n) : tableStage L A U E T n := by
  intro c k i m d a e
  have sub : V.sub (V.app L.K c) n := (map_at L.rank d).symm ▸ o.1 _ m
  exact (l c k i m d a e).trans (h.sufficient (l.restrict sub) k e).symm

theorem subFrame.sound (h : subFrame N I L E) (o : V.Ordinal n) (l : tableStage L A U E T n) :
    tableAgreement L E T N.S n := by
  obtain ⟨K,q⟩ := V.cut n (push L.C (push E (push L.K (push T (V.env N.S)))))
    (fun s => ∃ c a, V.mem c (s 1) ∧ V.mem a (s 2) ∧ V.atPair (s 3) c (s 0) ∧
      ¬ (V.atPair (s 4) c a ↔ V.atPair (s 5) c a)) (by int16410)
  intro c hc i m r a t
  by_contra bad
  obtain ⟨j,e,b⟩ := V.laws.foundation K (nonempty_set ((q _).mpr ⟨m,c,a,hc,t,r,bad⟩))
  obtain ⟨jn,d,x,dc,xe,k,z⟩ := (q _).mp e
  have earlier : tableAgreement L E T N.S j := by
    intro u uc y yj v w we
    by_contra fail
    exact b y yj ((q _).mpr ⟨o.1 _ jn _ yj,u,w,uc,we,v,fail⟩)
  have eq : V.app L.K d = j := map_at L.rank k
  exact z ((l _ dc j jn k _ xe).trans (h.sufficient (eq.symm ▸ earlier) dc xe))

end IU13B2.Dyadic.InternalTree.Loom
