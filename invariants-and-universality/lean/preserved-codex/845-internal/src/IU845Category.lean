import IU845Descent
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w C V n r A F : M}

/-- Relative to a prefix, flip every bit after that prefix. -/
def Flip (w n r t : M) := ∀ j, j ∈ₘ t ↔
  j ∈ₘ w ∧ ((j ∈ₘ n ∧ j ∈ₘ r) ∨ (¬ j ∈ₘ n ∧ ¬ j ∈ₘ r))

theorem ZF.flip (Z : ZF M) (w n r : M) : ∃ t, Flip w n r t := by
  apply Z.sep w (fun j => (j ∈ₘ n ∧ j ∈ₘ r) ∨ (¬ j ∈ₘ n ∧ ¬ j ∈ₘ r))
  change D (fun v : Fin 1 → M =>
    (v 0 ∈ₘ n ∧ v 0 ∈ₘ r) ∨ (¬ v 0 ∈ₘ n ∧ ¬ v 0 ∈ₘ r))
  by_formula

theorem Flip.inSpace {t : M} (h : Flip w n r t) (hc : Power w C) : t ∈ₘ C :=
  (hc t).mpr fun i hi => ((h i).mp hi).1

theorem Flip.same {t : M} (h : Flip w n r t) (hr : Sub r w) : MatchBits n r t := by
  intro j jn
  rw [h j]
  exact ⟨fun jr => ⟨hr j jr,.inl ⟨jn,jr⟩⟩,
    fun e => (e.2.resolve_right (fun a => a.1 jn)).2⟩

theorem Flip.reverses {t : M} (h : Flip w n r t) (hv : Free w V)
    (Z : ZF M) (hw : Omega w) (hn : n ∈ₘ w) (hr : Sub r w) : t ∈ₘ V ↔ ¬ r ∈ₘ V := by
  obtain ⟨B,hb⟩ := Z.hasDiff w r
  refine (hv.finite_change Z hw hn (fun j hj => ((h j).mp hj).1)
    (fun j hj => ((hb j).mp hj).1) ?_).trans (hv.1.diff hr hb)
  intro j jw nj
  simp only [h j,hb j,jw,nj,false_and,false_or,not_false_eq_true,true_and]

def Refines (w C S k a : M) := k ∈ₘ w ∧ a ∈ₘ C ∧
  ∀ x, x ∈ₘ C → MatchBits k a x → x ∈ₘ S

/-- Every nonempty basic cylinder admits a smaller nonempty basic
cylinder disjoint from the given set. -/
def Thin (w C S : M) := Sub S C ∧ ∀ k a, k ∈ₘ w → a ∈ₘ C →
  ∃ l b, l ∈ₘ w ∧ b ∈ₘ C ∧ Sub k l ∧ MatchBits k a b ∧
    ∀ x, x ∈ₘ C → MatchBits l b x → ¬ x ∈ₘ S
def ThinSequence (w C F : M) :=
  Graph F (fun i => i ∈ₘ w) (Thin w C)
def SmallCategory (w C A : M) := ∃ F, ThinSequence w C F ∧
  ∀ x, x ∈ₘ A → ∃ i S, At F i S ∧ x ∈ₘ S
def OpenTapes (w C A : M) := Sub A C ∧
  ∀ x, x ∈ₘ A → ∃ n, n ∈ₘ w ∧ Refines w C A n x
def HasBP (w C V : M) :=
  ∃ O F, OpenTapes w C O ∧ ThinSequence w C F ∧
    ∀ x, x ∈ₘ C → ¬ (x ∈ₘ V ↔ x ∈ₘ O) → ∃ i S, At F i S ∧ x ∈ₘ S

theorem ZF.transOmega (Z : ZF M) (hw : Omega w) :
    ∀ k, k ∈ₘ w → Sub k w := by
  apply Z.omegaInd hw (fun k => Sub k w)
  · unfold Sub
    by_formula
  · exact fun _ e x hx => (e x hx).elim
  · exact fun _ kw ih _ h x hx => ((h x).mp hx).elim (ih x) (fun e => e.symm ▸ kw)

theorem Flip.respects {b x y k : M} (e : Flip w n r b) (f : Flip w n x y)
    (match' : MatchBits k b x) (hr : Sub r w) : MatchBits k r y := by
  intro j jk
  rw [f j,← match' j jk,e j]
  by_cases jw : j ∈ₘ w
  · by_cases jn : j ∈ₘ n <;> simp [jw,jn]
  · simp [jw,show ¬ j ∈ₘ r from fun jr => jw (hr j jr)]

theorem Flip.inv {t : M} (h : Flip w n r t) (hr : Sub r w) : Flip w n t r := by
  intro j
  rw [h j]
  by_cases jw : j ∈ₘ w
  · by_cases jn : j ∈ₘ n <;> simp [jw,jn]
  · simp [jw,show ¬ j ∈ₘ r from fun jr => jw (hr j jr)]

def Saturate (w C n S T : M) := ∀ x, x ∈ₘ T ↔ x ∈ₘ C ∧
  (x ∈ₘ S ∨ ∃ y, Flip w n x y ∧ y ∈ₘ S)

theorem Thin.saturate {S T : M} (h : Thin w C S) (Z : ZF M)
    (hc : Power w C) (sat : Saturate w C n S T) : Thin w C T := by
  refine ⟨fun x hx => ((sat x).mp hx).1,?_⟩
  intro k a kw ac
  obtain ⟨l,b,lw,bc,kl,ab,out⟩ := h.2 k a kw ac
  obtain ⟨c,c'⟩ := Z.flip w n b
  obtain ⟨m,d,mw,dc,lm,cd,out'⟩ := h.2 l c lw (c'.inSpace hc)
  obtain ⟨e,e'⟩ := Z.flip w n d
  have be := c'.respects e' cd ((hc b).mp bc)
  refine ⟨m,e,mw,e'.inSpace hc,fun j hj => lm j (kl j hj),
    fun j hj => (ab j hj).trans (be j (kl j hj)),?_⟩
  intro x xc ex xt
  rcases ((sat x).mp xt).2 with xs|⟨y,hy,ys⟩
  · exact out x xc (fun j hj => (be j hj).trans (ex j (lm j hj))) xs
  · exact out' y (hy.inSpace hc) (e'.respects hy ex ((hc d).mp dc)) ys

set_option maxHeartbeats 850000 in
theorem ZF.saturateSequence (Z : ZF M) (hc : Power w C) (n : M)
    (hf : ThinSequence w C F) :
    ∃ G, ThinSequence w C G ∧
      ∀ i S, At F i S → ∃ T, At G i T ∧ Saturate w C n S T := by
  let R (i T : M) := ∃ S, At F i S ∧ Saturate w C n S T
  have d : D (fun v : Fin 2 → M => R (v 0) (v 1)) := by
    unfold R Saturate Flip
    by_formula
  have uniq : ∀ i, i ∈ₘ w → ∃! T, R i T := by
    intro i hi
    obtain ⟨S,hs⟩ := Graph.get hf hi
    have defn : D (fun v : Fin 1 → M =>
        v 0 ∈ₘ S ∨ ∃ y, Flip w n (v 0) y ∧ y ∈ₘ S) := by
      unfold Flip
      by_formula
    obtain ⟨T,ht⟩ := Z.sep C (fun x => x ∈ₘ S ∨ ∃ y, Flip w n x y ∧ y ∈ₘ S) defn
    refine ⟨T,⟨S,hs,ht⟩,?_⟩
    rintro D' ⟨S',hs',h⟩
    rw [Graph.uniq hf hs' hs] at h
    exact Z.ext _ _ fun x => (h x).trans (ht x).symm
  have ran : ∀ i, i ∈ₘ w → ∀ T, R i T → Thin w C T := by
    rintro i _ T ⟨S,hs,ht⟩
    exact (Graph.pair hf hs).2.saturate Z hc ht
  obtain ⟨G,hg,ge⟩ := Z.formGraph w R (Thin w C) d uniq ran
  refine ⟨G,hg,?_⟩
  intro i S hs
  have hi := (Graph.pair hf hs).1
  obtain ⟨T,ht⟩ := hg.get hi
  obtain ⟨S',hs',h⟩ := (ge i hi T).mp ht
  exact ⟨T,ht,Graph.uniq hf hs' hs ▸ h⟩

/-- BP for a free ultrafilter forces a nonempty basic open set to be
meager. The proof builds the covering sequence in the same model. -/
theorem free_bp_meager_open (Z : ZF M) (hw : Omega w) (hc : Power w C)
    (hv : Free w V) (bp : HasBP w C V) :
    ∃ n r A, n ∈ₘ w ∧ r ∈ₘ C ∧ Cylinder C n r A ∧ SmallCategory w C A := by
  obtain ⟨O,F,ho,hf,bad⟩ := bp
  have loc : ∃ n r, n ∈ₘ w ∧ r ∈ₘ C ∧
      ∀ x, x ∈ₘ C → MatchBits n r x → (x ∈ₘ O ↔ r ∈ₘ O) := by
    by_cases e : EmptySet O
    · obtain ⟨n,_,nw⟩ := hw.1.1
      exact ⟨n,w,nw,(hc w).mpr (fun _ h => h),
        fun x _ _ => iff_of_false (e x) (e w)⟩
    · obtain ⟨r,hr⟩ := Classical.not_forall.mp e
      have ro := Classical.byContradiction hr
      obtain ⟨n,nw,_,rc,h⟩ := ho.2 r ro
      exact ⟨n,r,nw,rc,fun x xc rx => iff_of_true (h x xc rx) ro⟩
  obtain ⟨n,r,nw,rc,loc'⟩ := loc
  have d : D (fun v : Fin 1 → M => MatchBits n r (v 0)) := by
    unfold MatchBits
    by_formula
  obtain ⟨A,ha⟩ := Z.sep C (MatchBits n r) d
  obtain ⟨G,hg,sat⟩ := Z.saturateSequence hc n hf
  refine ⟨n,r,A,nw,rc,ha,G,hg,?_⟩
  intro x hx
  obtain ⟨xc,rx⟩ := (ha x).mp hx
  obtain ⟨y,hy⟩ := Z.flip w n x
  have xy := hy.same ((hc x).mp xc)
  have yc := hy.inSpace hc
  have eo := (loc' x xc rx).trans (loc' y yc
    (fun j hj => (rx j hj).trans (xy j hj))).symm
  by_cases e : x ∈ₘ V ↔ x ∈ₘ O
  · have ne : ¬ (y ∈ₘ V ↔ y ∈ₘ O) := by
      intro e'
      have t := (e.trans eo).trans (e'.symm.trans (hy.reverses hv Z hw nw ((hc x).mp xc)))
      exact iff_not_self t
    obtain ⟨i,S,hs,ys⟩ := bad y yc ne
    obtain ⟨T,ht,hst⟩ := sat i S hs
    exact ⟨i,T,ht,(hst x).mpr ⟨xc,.inr ⟨y,hy,ys⟩⟩⟩
  · obtain ⟨i,S,hs,xs⟩ := bad x xc e
    obtain ⟨T,ht,hst⟩ := sat i S hs
    exact ⟨i,T,ht,(hst x).mpr ⟨xc,.inl xs⟩⟩
end IU845
