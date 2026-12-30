import B2InsideStage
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

theorem subFrame.stages (h : subFrame N I L E) (b : bankGiven V I p L A)
    (ip : I p) (e : I E) :
    ∀ n, V.mem n V.omega → ∃ T, I T ∧ tableStage L A U E T n := by
  obtain ⟨D,d,t⟩ := h.isZF.product b.codes.1 e
  obtain ⟨K,ik,q⟩ := h.isZF.power D d
  have stock : ∀ n, V.mem n V.omega → ∃ T, V.mem T K ∧ tableAgreement L E T N.S n := by
    apply V.induct (push K (push L.C (push L.K (push E (V.env N.S)))))
      (fun s => ∃ T, V.mem T (s 1) ∧ ∀ c, V.mem c (s 2) → ∀ i, V.mem i (s 0) →
        V.atPair (s 3) c i → ∀ a, V.mem a (s 4) → (V.atPair T c a ↔ V.atPair (s 5) c a))
      (by int16410)
    · exact ⟨V.empty,(q _).mpr ⟨h.isZF.zero,fun _ t => (V.laws.empty_spec _ t).elim⟩,
        fun _ _ _ z => (V.laws.empty_spec _ z).elim⟩
    rintro i w ⟨T,m,r⟩
    change tableAgreement L E T N.S i at r
    have s := (q T).mp m
    obtain ⟨G,g,f⟩ := (b.stepDef h.isZF 2 3 4 0 1).graph (s := push U (push E (V.env T)))
      h.isZF ip b.codes.1 e (inner_push (inner_push (fun _ => s.1) e) h.inside)
    have sub : V.sub G D := fun z a => (t _).mpr (f.1 z a)
    refine ⟨_,(q _).mpr ⟨g,sub⟩,?_⟩
    intro c cc j ji rj a ae
    have low : V.sub (V.app L.K c) i := by
      rw [map_at L.rank rj]
      rcases (V.mem_succ _ _).mp ji with m|rfl
      · exact (ord_mem V.omega_ord w).1 _ m
      exact fun _ t => t
    exact (f.2 c a cc ae).trans (h.sufficient (r.restrict low) cc ae)
  intro n o
  obtain ⟨T,v,a⟩ := stock n o
  exact ⟨T,((q _).mp v).1,a.stage h (ord_mem V.omega_ord o)⟩

theorem bankGiven.stageDef (h : SharpActualInnerZF V I) (b : bankGiven V I p L A) (u e t n : Nat) :
    insideDef V I p (fun s => tableStage L A (s u) (s e) (s t) (s n)) := by
  unfold tableStage
  apply givenField.all b.codes h
  apply insideDef.allMem h
  apply insideDef.imp
  · apply givenField.edge h b.rank
  apply insideDef.allMem h
  apply insideDef.iff
  · apply insideDef.pair h
  apply bankGiven.stepDef h b

def rowTruth (V : ZFCModel.{0}) (I : V.obj → Prop) (L : Lexicon V) (A U E c a : V.obj) :=
  ∃ n, V.mem n V.omega ∧ (∃ i, V.mem i n ∧ V.atPair L.K c i) ∧
    ∃ T, I T ∧ tableStage L A U E T n ∧ V.atPair T c a

theorem subFrame.truth (h : subFrame N I L E) (b : bankGiven V I p L A)
    (ip : I p) (e : I E) (cc : V.mem c L.C) (ae : V.mem a E) :
    rowTruth V I L A U E c a ↔ V.atPair N.S c a := by
  constructor
  · rintro ⟨n,nw,⟨i,m,k⟩,T,_,s,d⟩
    exact (h.sound (ord_mem V.omega_ord nw) s _ cc _ m k _ ae).mp d
  intro d
  obtain ⟨w,k⟩ := L.rank.2 c cc
  have nw := V.laws.infinity.1.2 _ w
  have m := (V.mem_succ _ _).mpr (Or.inr (rfl : V.app L.K c = _))
  obtain ⟨T,v,s⟩ := h.stages b ip e _ nw
  exact ⟨_,nw,⟨_,m,k⟩,T,v,s,(h.sound (ord_mem V.omega_ord nw) s _ cc _ m k _ ae).mpr d⟩

end IU13B2.Dyadic.InternalTree.Loom
