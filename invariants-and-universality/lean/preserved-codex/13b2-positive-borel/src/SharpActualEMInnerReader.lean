import SharpActualEMInnerStock
import SharpMarkedHistorySyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 48000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U A : V.obj} {I : V.obj → Prop}
private theorem emStockRead (tr : ∀ x y, I x → V.mem y x → I y)
    (s : Nat → V.obj) (sc : ∀ k, I (s k)) :
    sharpClassSat V.mem I s sharpBNewStock ↔ ∀ a, I a →
      (V.mem a (s 1) ↔ V.Map a (s 5) (s 3)) := by
  change (∀ a, I a → sharpClassSat V.mem I (push a s)
    (sharpFIff (.mem 0 2) (sharpBMap 0 6 4).compile)) ↔ _
  refine forall_congr' fun a => imp_congr_right fun ac => ?_
  refine (sharp_class_iff _ _ _ _ _).trans (iff_congr Iff.rfl ?_)
  exact ((sharpBMap 0 6 4).absolute I tr _ (sharp_inner_env_push sc ac)).trans
    (sharp_bmap_sat _ _ _ _)

/-- The same parser prefix is shared by the literal truth formula
and the Def formula. Its witnesses identify both stocks on any
transitive carrier. Membership of the two stocks is a conclusion
in the forward direction. -/
theorem sharp_actual_em_frame_read
    (tr : ∀ x y, I x → V.mem y x → I y)
    (J : SharpTruthFrame V U A) (root : SharpFrameRootSyntax J) (W : V.obj)
    (ok : ∀ k, I (sharpNewDefParameters J W k))
    (full : ∀ a, V.mem a J.E ↔ I a ∧ V.Map a V.omega U) (f : Formula) :
    sharpClassSat V.mem I (sharpNewDefParameters J W)
      (sharpFEx (sharpFEx (sharpFAnd sharpBNewStock
        (sharpFAnd sharpBNewSupport.compile (sharpFAnd sharpBNewEquations.compile f))))) ↔
      I J.E ∧ I J.S ∧ sharpClassSat V.mem I (sharpNewFrameParams J J.S W) f := by
  simp only [sharp_sat_exist_class,sharp_sat_and_class]
  have tc (E S : V.obj) (e : I E) (v : I S) (k : Nat) : I (sharpNewFrameCandidate J S E W k) :=
    sharp_inner_env_push (sharp_inner_env_push ok e) v k
  constructor
  · rintro ⟨E,ei,S,si,hstock,hsupport,hequations,hrows⟩
    let t := sharpNewFrameCandidate J S E W
    have stock := (emStockRead tr t (tc E S ei si)).mp hstock
    have he : E = J.E := V.laws.ext _ _ fun a => by
      rw [full]
      exact ⟨fun h => by
        have ai := tr _ _ ei h
        exact ⟨ai,(stock a ai).mp h⟩,
        fun ⟨ai,m⟩ => (stock a ai).mpr m⟩
    subst E
    have ht : t = sharpNewFrameParams J S W := sharp_new_frame_candidate J S W
    have su := (sharp_bnew_support_on_frame J S W).mp (ht ▸
      (sharpBNewSupport.absolute I tr t (tc J.E S ei si)).mp hsupport)
    have eqns := (sharp_bnew_equations_on_frame J S W).mp (ht ▸
      (sharpBNewEquations.absolute I tr t (tc J.E S ei si)).mp hequations)
    have hs := sharp_frame_direct_unique J root su eqns
    subst S
    exact ⟨ei,si,ht ▸ (show sharpClassSat V.mem I t f from hrows)⟩
  · rintro ⟨ec,sc,rows⟩
    let t := sharpNewFrameCandidate J J.S J.E W
    have ht : t = sharpNewFrameParams J J.S W := sharp_new_frame_candidate J J.S W
    have ac := tc J.E J.S ec sc
    refine ⟨J.E,ec,J.S,sc,(emStockRead tr t ac).mpr ?_,
      (sharpBNewSupport.absolute I tr t ac).mpr ?_,
      (sharpBNewEquations.absolute I tr t ac).mpr ?_,?_⟩
    · intro a ha
      exact (full a).trans ⟨And.right,fun h => ⟨ha,h⟩⟩
    · exact ht.symm ▸ (sharp_bnew_support_on_frame J J.S W).mpr (fun x h => ((J.truth x).mp h).1)
    · apply ht.symm ▸ (sharp_bnew_equations_on_frame J J.S W).mpr
      intro c a cc ae
      exact (J.truth _).trans ⟨
        fun h => (sharp_frame_direct_equation J root cc ae).mp h.2,
        fun h => ⟨(J.nodes _).mpr ⟨c,a,cc,ae,rfl⟩,(sharp_frame_direct_equation J root cc ae).mpr h⟩⟩
    · change sharpClassSat V.mem I t f
      rw [ht]
      exact rows

def sharpEMReadStep (V : ZFCModel.{0}) (C : V.obj → Prop) (w : Nat → V.obj)
    (U W : V.obj) : Prop :=
  sharpClassSat V.mem C (push W (push U w)) sharpFNewBaseStep
/-- Exact handling of the empty domain, and reduction of nonempty
domains to the original nonempty parser. Slot 2 of w is the empty
set, since the two graph arguments have not yet been pushed. -/
theorem sharp_actual_em_base_cases
    (tr : ∀ x y, I x → V.mem y x → I y)
    (w : Nat → V.obj) (wc : ∀ n, I (w n)) (zero : w 2 = V.empty)
    {W : V.obj} (uc : I U) (zc : I W) :
    sharpEMReadStep V I w U W ↔ (U = V.empty ∧ W = V.singleton V.empty) ∨
      (U ≠ V.empty ∧ sharpClassSat V.mem I (push W (push U w)) sharpFNewDef) := by
  let s := push W (push U w)
  have valid : ∀ n, I (s n) := sharp_inner_env_push (sharp_inner_env_push wc uc) zc
  have e : s 4 = V.empty := zero
  have base : sharpClassSat V.mem I s
      (((SharpBoundedFormula.mem 4 0).and (.allMem 0 (.eq 0 5))).compile) ↔
      W = V.singleton V.empty := by
    rw [SharpBoundedFormula.absolute _ I tr s valid,SharpBoundedFormula.sat_and]
    change (V.mem (s 4) W ∧ ∀ x, V.mem x W → x = s 4) ↔ _
    rw [e]
    exact ⟨fun ⟨h,j⟩ => V.laws.ext _ _ fun x => ⟨fun hx =>
      (V.laws.pair_spec _ _ _).mpr (.inl (j x hx)),fun hx =>
      ((V.laws.pair_spec _ _ _).mp hx).elim (fun eq => eq.symm ▸ h) (fun eq => eq.symm ▸ h)⟩,
      fun h => by subst W; exact ⟨(V.laws.pair_spec _ _ _).mpr (.inl rfl),fun x hx =>
        ((V.laws.pair_spec _ _ _).mp hx).elim id id⟩⟩
  change sharpClassSat V.mem I s sharpFNewBaseStep ↔ _
  unfold sharpFNewBaseStep
  rw [sharp_sat_and_class]
  change ((U = s 4 → _) ∧ (U ≠ s 4 → sharpClassSat V.mem I s sharpFNewDef)) ↔ _
  rw [base,e]
  constructor
  · intro h
    by_cases q : U = V.empty
    · exact .inl ⟨q,h.1 q⟩
    · exact .inr ⟨q,h.2 q⟩
  · rintro (⟨h,r⟩|⟨h,r⟩)
    · exact ⟨fun _ => r,fun n => (n h).elim⟩
    · exact ⟨fun q => (h q).elim,fun _ => r⟩

/-- The frame exposes only parser and assignment data. The root stock
is allowed to be a proper substock. Its tables must be the ones at
the given valuation, in particular slot 8 of w carries A. -/
structure SharpEMFrameAt (V : ZFCModel.{0}) (I : V.obj → Prop)
    (w : Nat → V.obj) (U A : V.obj) (J : SharpTruthFrame V U A) : Prop where
  params : ∀ W, sharpNewDefParameters J W = push W (push U w)
  root : SharpFrameRootSyntax J
  codes : SharpEMParserRoots V J.C
  seed : ∃ a, V.mem a J.E
  full : ∀ a, V.mem a J.E ↔ I a ∧ V.Map a V.omega U
private theorem emMountedFrame
    {I : V.obj → Prop} {w : Nat → V.obj} {K : V.obj} (G : SharpEMGrammarAt V A w K)
    (J : SharpTruthFrame V U A)
    (jC : J.C = w 0) (jEL : J.EL = w 3) (jER : J.ER = w 4)
    (jML : J.ML = w 5) (jMR : J.MR = w 6) (jM : J.Mk = w 7)
    (jl : J.Fl = w 9) (jr : J.Fr = w 10) (jb : J.Bdy = w 11)
    (seed : ∃ a, V.mem a J.E) (full : ∀ a, V.mem a J.E ↔ I a ∧ V.Map a V.omega U) :
    SharpEMFrameAt V I w U A J := by
  have ji (e k i : V.obj) (h : V.mem (V.ordered (V.ordered e k) i) J.C) : V.mem i V.omega := by
    obtain ⟨_,_,_,_,_,_,_,io,eq,_⟩ := G.codes.valid _ (jC ▸ h)
    exact (ordered_inj (M := V) eq).2.symm ▸ io
  have root : SharpFrameRootSyntax J := ⟨ji,
    jC.symm ▸ jEL.symm ▸ G.el,jC.symm ▸ jER.symm ▸ G.er,
    jC.symm ▸ jML.symm ▸ G.ml,jC.symm ▸ jMR.symm ▸ G.mr,
    jC.symm ▸ jM.symm ▸ G.mk,jC.symm ▸ jl.symm ▸ G.fl,
    jC.symm ▸ jr.symm ▸ G.fr,jC.symm ▸ jb.symm ▸ G.body⟩
  refine ⟨?_,root,jC.symm ▸ G.codes,seed,full⟩
  intro W
  funext n
  rcases n with _|_|_|_|_|_|_|_|_|_|_|_|_|_|n
  · rfl
  · rfl
  · exact jC
  · exact G.omega.symm
  · exact G.zero.symm
  · exact jEL
  · exact jER
  · exact jML
  · exact jMR
  · exact jM
  · exact G.marked.symm
  · exact jl
  · exact jr
  · exact jb
  · exact (G.tail n).symm

/-- The old model supplies its own parser stocks by the checked
ranked inner-frame construction. All ordinal closure used here
belongs to the source class. -/
theorem sharp_actual_em_old_frame {B : V.obj}
    {v : Nat → V.obj} {K : V.obj} (G : SharpEMGrammarAt V A v K)
    (vc : ∀ n, sharpLiteralConstructible V B (v n)) (kc : sharpLiteralConstructible V B K)
    (uc : sharpLiteralConstructible V B U) (ne : U ≠ V.empty) :
    ∃ J, SharpEMFrameAt V (sharpLiteralConstructible V B) v U A J ∧
      sharpLiteralConstructible V B J.E ∧ sharpLiteralConstructible V B J.S := by
  have Z := sharp_actual_em_inner_zf V B
  obtain ⟨p,f,hf⟩ := sharp_constructible_class_formula V B
  have code (x : V.obj) : f.holds V.mem (push x (push p (V.env p))) ↔
      sharpLiteralConstructible V B x := by
    have eq : push p (V.env p) = V.env p := by
      funext n
      cases n <;> rfl
    rw [eq]
    exact hf x
  obtain ⟨J,jC,jEL,jER,jML,jMR,jM,jl,jr,jb,ec,_,sc,full⟩ :=
    sharp_actual_inner_truth_frame Z f p p code uc (vc 0) kc (vc 3) (vc 4) (vc 5) (vc 6)
      (vc 7) (show sharpLiteralConstructible V B A from G.marked ▸ vc 8) (vc 9) (vc 10) (vc 11)
      G.rank (fun _ _ h => (sharp_rel_bound_cross G.body h).2) G.lower
  have existsX : ∃ x, V.mem x U := Classical.byContradiction fun no =>
    ne (V.laws.ext _ _ fun x => ⟨fun h => (no ⟨x,h⟩).elim,fun h => (V.laws.empty_spec _ h).elim⟩)
  obtain ⟨x,xu⟩ := existsX

  obtain ⟨g,gm,_⟩ := sharp_em_constant_assignment xu
  obtain ⟨a,ac,am,_⟩ := Z.padded uc V.laws.infinity.1.1 gm
  exact ⟨J,emMountedFrame G J jC jEL jER jML jMR jM jl jr jb
    ⟨a,(full a).mpr ⟨ac,am⟩⟩ full,ec,sc⟩

end IU13B2.Dyadic.InternalTree.Loom
