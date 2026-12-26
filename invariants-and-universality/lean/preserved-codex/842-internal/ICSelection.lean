import ICLawCode
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

variable {κ D P T U W : V}
def nearLaw (z w C f s i M : V) :=
  ∃ r t u, G M C r ∧ G f i t ∧ plus z w r t u ∧ sub s u
noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem approach (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) (pk : prob z w (allY Y) Y κ) :
    ∃ f, fn f (N w) (fits z w C q κ) ∧
      ∀ M, fits z w C q κ M → ∀ i : NN h, ∀ m, G f i.val m →
        mass h M C ≤ mass h m C + i.fee := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨F,pF⟩ := h.namedFits C q κ
  obtain ⟨D,pD⟩ := h.repl F (fun M t => G M C t) (by fm) (fun M mf =>
    ((pF M).mp mf).1.1.2 C (.refl _))
  have ok (t : V) (td : e t D) : cut z w t ∧ sub t (1 : Mass h).val := by
    obtain ⟨M,mf,mt⟩ := (pD _).mp td
    have fit := (pF _).mp mf
    have bd := (h.allowIff fq pk.1 fit.1).mp fit _ _ (.refl _) (invFull fq)
    rw [h.massOne pk] at bd
    rw [← h.valMass fit.1 mt]
    exact ⟨(mass h M C).ok,bd⟩
  have ins {M : V} (fit : fits z w C q κ M) :=
    (pD _).mpr ⟨M,(pF _).mpr fit,h.atMass fit.1 (.refl _)⟩
  obtain ⟨b,fb⟩ := h.fitsZero fq pk.1
  obtain ⟨s,sv⟩ := h.supMass D 1 ok
  obtain ⟨g,fg,pg⟩ := h.feeSeries
  obtain ⟨T,_,pT⟩ := h.relSet w F (nearLaw z w C g s.val) (by fm)
  obtain ⟨f,ff,pf⟩ := h.choiceCoded ad cantor (h.fitsCoded (q := q) (κ := κ) ad cantor) T (by
    intro i ni
    let d : NN h := ⟨i,ni⟩
    obtain ⟨t,td,lt⟩ := h.nearSup s sv (fun _ td => (ok _ td).1)
      ⟨_,ins fb⟩ (NN.feeLt d.nextGt)
    obtain ⟨M,mf,mt⟩ := (pD _).mp td
    exact ⟨M,(pF _).mp mf,(pT _ _).mpr ⟨ni,mf,_,_,_,mt,pg d,Mass.sum t d.fee,
      show s ≤ t + d.fee from (le_add_of_nonneg_right (Mass.nn _)).trans lt⟩⟩)
  refine ⟨f,ff,?_⟩
  intro M fit i m im
  obtain ⟨_,_,r,t,u,mr,it,pu,su⟩ := (pT _ _).mp (pf _ _ im)
  rw [fg.unique it (pg i) i.nat,← h.valMass (ff.typed im).2.1 mr] at pu
  rw [h.plusUnique pu (Mass.sum _ _)] at su
  exact le_trans (show mass h M C ≤ s from fun _ e => (sv _).mpr ⟨_,ins fit,e⟩) su

theorem largestMass (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) (pk : prob z w (allY Y) Y κ) :
    ∃ r, rep z w C Y q r ∧ leM r κ ∧
      ∀ m, rep z w C Y q m → leM m κ → mass h m Y ≤ mass h r Y := by
  obtain ⟨f,ff,pf⟩ := h.approach ad cantor fq pk
  obtain ⟨R,oR,all⟩ := h.dominateScheduled ad cantor fq pk ff
  obtain ⟨r,⟨lr,rt⟩,_⟩ := h.pushExists fq oR.1
  refine ⟨r,(h.rep_iff_lifted ad cantor fq).mpr ⟨lr,R,rt⟩,
    (h.allowedLift fq pk.1 lr rt).mp oR,?_⟩
  intro m rm mk
  obtain ⟨lm,M,mt⟩ := (h.rep_iff_lifted ad cantor fq).mp rm
  have oM := (h.allowedLift fq pk.1 lm mt).mpr mk
  rw [← (h.liftedIff fq lm oM.1).mp mt _ _ (.refl _) (invFull fq),
      ← (h.liftedIff fq lr oR.1).mp rt _ _ (.refl _) (invFull fq)]
  apply NN.squeeze
  intro i
  obtain ⟨a,ia⟩ := ff.val i.nat
  exact (pf _ oM i _ ia).trans (add_le_add (all _ _ (.refl _) (invFull fq) _ _ ia) le_rfl)
end ZF
end
end IU842
