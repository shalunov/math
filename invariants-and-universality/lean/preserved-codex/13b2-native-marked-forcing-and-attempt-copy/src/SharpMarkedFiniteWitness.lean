import SharpMarkedWitnessClosure
import SharpFiniteFormulaSupport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpLitWitness (V : ZFCModel.{0}) (p g x : V.obj) (f : Formula) : Prop :=
  sharpDefSat V 2 (push (.slot 0) (fun n => .graph 1 n)) (push x (push g (V.env p))) f

def sharpFiniteWitness (V : ZFCModel.{0}) (om p A B : V.obj) (fs : List Formula) : Prop :=
  ∀ f ∈ fs, ∀ g, V.Map g om A →
    (∃ x, sharpPackedConstructible V p x ∧ sharpLitWitness V p g x f) →
    ∃ x, V.mem x B ∧ sharpLitWitness V p g x f

theorem sharp_lit_witness_def (V : ZFCModel.{0}) (p g x : Nat) (f : Formula) :
    V.D (fun s => sharpLitWitness V (s p) (s g) (s x) f) :=
  D.congr (sharp_coded_witness_formula_def V p g x f) (sharp_coded_witness_env_eq V f p g x)

theorem sharp_finite_witness_def (V : ZFCModel.{0}) (om p A B : Nat) (fs : List Formula) :
    V.D (fun s => sharpFiniteWitness V (s om) (s p) (s A) (s B) fs) := by
  induction fs with
  | nil =>
    exact D.congr (D.equal V 0 0) (fun s =>
      ⟨fun _ f h => (List.not_mem_nil h).elim,fun _ => rfl⟩)
  | cons f fs ih =>
    let head (s : Nat → V.obj) := ∀ g, V.Map g (s om) (s A) →
      (∃ x, sharpPackedConstructible V (s p) x ∧ sharpLitWitness V (s p) g x f) →
      ∃ x, V.mem x (s B) ∧ sharpLitWitness V (s p) g x f
    have dhead : V.D head := by
      unfold head
      apply D.every
      apply D.imp (D.graph V 0 (om+1) (A+1))
      apply D.imp
      · exact D.some ((sharp_packed_constructible_definable V (p+2) 0).both
          (sharp_lit_witness_def V (p+2) 1 0 f))
      · exact D.some ((D.atom V 0 (B+2)).both (sharp_lit_witness_def V (p+2) 1 0 f))
    apply D.congr (dhead.both ih)
    intro s
    exact ⟨fun ⟨head,tail⟩ f' hf => (List.mem_cons.mp hf).elim (fun e => e.symm ▸ head) (tail _),
      fun all => ⟨all f (List.mem_cons_self),fun f' hf => all f' (List.mem_cons_of_mem _ hf)⟩⟩

theorem sharp_finite_witness_monotone {om p A B B' : V.obj} {fs : List Formula}
    (h : sharpFiniteWitness V om p A B fs) (sub : V.sub B B') :
    sharpFiniteWitness V om p A B' fs := by
  intro f hf g gm h'
  obtain ⟨x,xb,xf⟩ := h f hf g gm h'
  exact ⟨x,sub _ xb,xf⟩

theorem sharp_marked_finite_formula_witness_bound (V : ZFCModel.{0})
    (Par p A : V.obj) (same : sharpPackedMarkedStepBase V p = sharpMarkedDefBase V Par)
    (fs : List Formula) :
    ∃ b B, V.Ordinal b ∧ relativeLast V (sharpPackedMarkedStepBase V p) b B ∧
      sharpFiniteWitness V V.omega p A B fs := by
  induction fs with
  | nil =>
    have oz : V.Ordinal V.empty := ⟨fun x h => (V.laws.empty_spec _ h).elim,
      fun x h => (V.laws.empty_spec _ h).elim,fun x _ h => (V.laws.empty_spec _ h).elim⟩
    obtain ⟨F,hF⟩ := sharp_actual_marked_history_base V Par V.empty oz
    have mF := hF
    obtain ⟨_,_,rfl,m,_⟩ := mF
    have h : relativeLast V (sharpMarkedDefBase V Par) V.empty (V.app F V.empty) :=
      ⟨F,hF,(m.2 _ ((V.mem_succ _ _).mpr (.inr rfl))).2⟩
    exact ⟨_,_,oz,same.symm ▸ h,fun g hg => (List.not_mem_nil hg).elim⟩
  | cons f fs ih =>
    obtain ⟨b,B,ob,hb,wB⟩ := ih
    obtain ⟨c,C,oc,hc,wC⟩ := sharp_marked_one_formula_witness_bound V Par A f
    have ce : sharpPackedConstructible V p = sharpLiteralConstructible V Par := by
      funext x
      apply propext
      unfold sharpPackedConstructible sharpLiteralConstructible
      rw [same]
    have cf : sharpFiniteWitness V V.omega p A C [f] := by
      intro j hj g gm supp
      have fj : j = f := List.mem_singleton.mp hj
      subst j
      obtain ⟨x,xc,xf⟩ := supp
      have q := sharp_coded_witness_formula_agrees V (p := p) (x := x) gm f
      rw [ce] at q
      obtain ⟨y,yC,yf⟩ := wC g gm ⟨x,ce ▸ xc,q.mp xf⟩
      have q' := sharp_coded_witness_formula_agrees V (p := p) (x := y) gm f
      rw [ce] at q'
      exact ⟨y,yC,q'.mpr yf⟩
    have comb (D : V.obj) (h : sharpFiniteWitness V V.omega p A D [f])
        (k : sharpFiniteWitness V V.omega p A D fs) :
        sharpFiniteWitness V V.omega p A D (f :: fs) := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact h _ (List.mem_singleton.mpr rfl)
      · exact k _ hj
    rcases sharp_ordinal_trichotomy ob oc with e|e|e
    · refine ⟨c,C,oc,same.symm ▸ hc,comb C cf ?_⟩
      exact sharp_finite_witness_monotone wB (sharp_marked_last_monotone ob oc (same ▸ hb) hc (.inl e))
    · refine ⟨c,C,oc,same.symm ▸ hc,comb C cf ?_⟩
      exact sharp_finite_witness_monotone wB (sharp_marked_last_monotone ob oc (same ▸ hb) hc (.inr e))
    · refine ⟨b,B,ob,hb,comb B ?_ wB⟩
      exact sharp_finite_witness_monotone cf (sharp_marked_last_monotone oc ob hc (same ▸ hb) (.inr e))

end IU13B2.Dyadic.InternalTree.Loom
