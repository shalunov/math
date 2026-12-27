import UseBoundMu

/-! One and the same total recursive graph works for all oracle names
and inputs of a given internal program. The induction is by separation
inside the carrier of families, including nonstandard programs. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 6000000
variable {o F t q : V}

private theorem bdirect (r : h.BR o) {f y : V}
    (spec : ∀ i v : BN M, M.App f i.val v.val ↔ r i = v) :
    h.BTrack q y f ((BR.S h o).comp (r.comp (BR.R h o))).g := by
  intro i v hi hv
  apply h.bconst
  intro n s c
  rw [h.bhit_bn _ ⟨s,h.bcode_nat c⟩ ⟨i,hi⟩ ⟨v,hv⟩,spec ⟨i,hi⟩ ⟨v,hv⟩]
  simp only [BR.comp_app,BR.r,BR.s,h.bs_eq]

private theorem binit (ho : M.E o h.tape) (u : h.UFamily F)
    (init : ∀ y f, M.App F y f → h.UInit t f) :
    ∃ r : h.BR o, ∀ y f, M.App F y f → h.BTrack q y f r.g := by
  obtain ⟨g,_,og,_⟩ := u.1.2 _ ho
  have tag : ULabel M t True True True True := by
    rcases init _ _ og with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
    · exact .inl ⟨e,trivial⟩
    · exact .inr (.inl ⟨e,trivial⟩)
    · exact .inr (.inr (.inl ⟨e,trivial⟩))
    · exact .inr (.inr (.inr ⟨e,trivial⟩))
  rcases tag with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
  · refine ⟨_,fun y f yf => h.bdirect (BR.Z h o) ?_⟩
    have go := h.use_labels (show ULabel M t True False False False from .inl ⟨e,trivial⟩)
      (init _ _ yf)
    simp only [false_and,true_and,or_false] at go
    intro i v
    rw [go _ _ i.property,BR.z]
    exact ⟨fun u => Subtype.ext u.symm,fun u => congrArg Subtype.val u.symm⟩
  · refine ⟨_,fun y f yf => h.bdirect (BR.S h o) ?_⟩
    have go := h.use_labels (show ULabel M t False True False False from .inr (.inl ⟨e,trivial⟩))
      (init _ _ yf)
    simp only [false_and,true_and,false_or,or_false] at go
    intro i v
    rw [go _ _ i.property,BR.s]
    exact ⟨fun u => Subtype.ext u.symm,fun u => congrArg Subtype.val u.symm⟩
  · refine ⟨_,fun y f yf => h.bdirect (BR.L h o) ?_⟩
    have go := h.use_labels (show ULabel M t False False True False from
      .inr (.inr (.inl ⟨e,trivial⟩))) (init _ _ yf)
    simp only [false_and,true_and,false_or,or_false] at go
    intro i v
    obtain ⟨a,b,rfl⟩ := h.bsplit i
    rw [go _ _ (h.bp a b).property,BR.l]
    exact ⟨fun ⟨_,w⟩ => Subtype.ext (h.enc_inj (h.benc a b) w).1,
      fun w => w ▸ ⟨_,h.benc a b⟩⟩
  · refine ⟨_,fun y f yf => h.bdirect (BR.R h o) ?_⟩
    have go := h.use_labels (show ULabel M t False False False True from
      .inr (.inr (.inr ⟨e,trivial⟩))) (init _ _ yf)
    simp only [false_and,true_and,false_or] at go
    intro i v
    obtain ⟨a,b,rfl⟩ := h.bsplit i
    rw [go _ _ (h.bp a b).property,BR.r]
    exact ⟨fun ⟨_,w⟩ => Subtype.ext (h.enc_inj (h.benc a b) w).2,
      fun w => w ▸ ⟨_,h.benc a b⟩⟩

/-- Separation for the induction invariant. -/
private theorem bcarrier (o q : V) :
    ∃ W, ∀ F, M.E F W ↔ h.UFamily F ∧
      ∃ r : h.BR o, ∀ y f, M.App F y f → h.BTrack q y f r.g := by
  obtain ⟨C,ec⟩ := h.sep (h.space M.N M.N) (fun r => h.TuringLe r o)
    (FO.subst₂ (p := h.TuringLe) h.turing_fo .root .c)
  obtain ⟨S,cs⟩ := h.use_carrier
  obtain ⟨W,ew⟩ := h.sep S (fun F => ∃ r, M.E r C ∧
    ∀ y f, M.App F y f → h.BTrack q y f r) (by unfold BTrack BRun BCode BHit Sub Enc; zf_form)
  refine ⟨W,fun F => ?_⟩
  rw [ew,cs]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨r,hr,u⟩
    obtain ⟨fr,le⟩ := (ec r).mp hr
    exact ⟨⟨r,h.space_iff.mp fr,le⟩,u⟩
  · rintro ⟨r,u⟩
    exact ⟨r.g,(ec _).mpr ⟨h.space_iff.mpr r.rt.1,r.rt.2⟩,u⟩

variable {G A : V}
private theorem bnode (ho : M.E o h.tape) (ug : h.UFamily G) (ua : h.UFamily A) (uf : h.UFamily F)
    {r w : h.BR o}
    (tg : ∀ y g, M.App G y g → h.BTrack q y g r.g)
    (ta : ∀ y a, M.App A y a → h.BTrack q y a w.g)
    (act : ∀ y g a f, M.App G y g → M.App A y a → M.App F y f → h.UAct t g a f) :
    ∃ z : h.BR o, ∀ y f, M.App F y f → h.BTrack q y f z.g := by
  obtain ⟨g,_,og,_⟩ := ug.1.2 _ ho
  obtain ⟨a,_,oa,_⟩ := ua.1.2 _ ho
  obtain ⟨f,_,of',_⟩ := uf.1.2 _ ho
  rcases act _ _ _ _ og oa of' with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
  · refine ⟨r.bpair w,?_⟩
    intro y b yb
    have hy := (h.app_mem uf.1 yb).1
    obtain ⟨g',_,yg,_⟩ := ug.1.2 _ hy
    obtain ⟨a',_,ya,_⟩ := ua.1.2 _ hy
    have go := h.use_labels (show ULabel M t True False False False from
      .inl ⟨e,trivial⟩) (act _ _ _ _ yg ya yb)
    simp only [false_and,true_and,or_false] at go
    exact h.bpair_rule (ug.2 _ _ yg).1 (ua.2 _ _ ya).1 (tg _ _ yg) (ta _ _ ya) go
  · refine ⟨r.bcomp w,?_⟩
    intro y b yb
    have hy := (h.app_mem uf.1 yb).1
    obtain ⟨g',_,yg,_⟩ := ug.1.2 _ hy
    obtain ⟨a',_,ya,_⟩ := ua.1.2 _ hy
    have go := h.use_labels (show ULabel M t False True False False from
      .inr (.inl ⟨e,trivial⟩)) (act _ _ _ _ yg ya yb)
    simp only [false_and,true_and,false_or,or_false] at go
    exact h.bcomp_rule (ua.2 _ _ ya).1 (tg _ _ yg) (ta _ _ ya) go
  · refine ⟨r.bprim w,?_⟩
    intro y b yb
    have hy := (h.app_mem uf.1 yb).1
    obtain ⟨g',_,yg,_⟩ := ug.1.2 _ hy
    obtain ⟨a',_,ya,_⟩ := ua.1.2 _ hy
    have go := h.use_labels (show ULabel M t False False True False from
      .inr (.inr (.inl ⟨e,trivial⟩))) (act _ _ _ _ yg ya yb)
    simp only [false_and,true_and,false_or,or_false] at go
    exact h.bprim_rule (tg _ _ yg) (ta _ _ ya) go
  · refine ⟨r.bsearch,?_⟩
    intro y b yb
    have hy := (h.app_mem uf.1 yb).1
    obtain ⟨g',_,yg,_⟩ := ug.1.2 _ hy
    obtain ⟨a',_,ya,_⟩ := ua.1.2 _ hy
    have go := h.use_labels (show ULabel M t False False False True from
      .inr (.inr (.inr ⟨e,trivial⟩))) (act _ _ _ _ yg ya yb)
    simp only [false_and,true_and,false_or] at go
    exact h.bsearch_rule (ug.2 _ _ yg).1 (tg _ _ yg) go

theorem bounded_program (ho : M.E o h.tape) (prog : h.UProgram F) :
    ∃ r : h.BR o, ∀ y f, M.App F y f → h.BTrack (BR.read h o).g y f r.g := by
  obtain ⟨W,ew⟩ := h.bcarrier o (BR.read h o).g
  refine ((ew F).mp (prog.2 W ⟨?_,?_,?_⟩)).2
  · intro H u seed
    refine (ew _).mpr ⟨u,BR.read h o,?_⟩
    intro y f yf
    obtain rfl := h.app_unique u.1 yf (seed _ (h.app_mem u.1 yf).1)
    exact h.bseed
  · intro t H _ u init
    exact (ew _).mpr ⟨u,h.binit ho u init⟩
  · intro t G A H _ wg wa u act
    obtain ⟨ug,r,tg⟩ := (ew G).mp wg
    obtain ⟨ua,w,ta⟩ := (ew A).mp wa
    exact (ew _).mpr ⟨u,h.bnode ho ug ua u tg ta act⟩

end IU872.ZF.Ops.Model

