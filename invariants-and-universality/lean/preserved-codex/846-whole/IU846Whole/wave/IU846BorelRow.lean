import IU846Canonical

/-! The actual G-delta in the category arm is Borel in the original
Cantor sigma algebra. It includes the entire comeager witness. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal IU822Internal.DiagProb
namespace IU846.Dense
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K L V x : M}

def excluded (d : Data M) (V x i A : M) :=
  spec A (fun t => E t d.C ∧ ¬ (∀ a, ap V i a → i ≠ d.z → Data.rect a x t))

theorem borelRow (h : d.Inputs K) (v : d.test L V) (c : categoryRow d V x) :
    ∃ B, d.bor B ∧ comeager B ∧ spec B (fun t => E t d.C ∧
      ∀ i a, ap V i a → i ≠ d.z → Data.rect a x t) := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf822 h.zf
  have u (i : M) (_ : d.N i) : ∃! A, excluded d V x i A := by
    obtain ⟨A,e⟩ := (zf842 h.zf).sep d.C
      (fun t => ¬ (∀ a, ap V i a → i ≠ d.z → Data.rect a x t)) (by fm)
    exact ⟨A,e,fun _ b => h.zf.unique b e⟩
  obtain ⟨Y,ey⟩ := h.zf.power d.C
  obtain ⟨f,ff,ef⟩ := (zf842 h.zf).assign d.w (excluded d V x) (by fm) (el Y) u
    (fun _ _ _ e => (ey _).mpr (fun _ a => ((e _).mp a).1))
  have seq : sequenceIn f Y := ⟨_,omega822 h.zf,(graph822 _ _ _).mpr (fn842.mp ff)⟩
  have bor (i A : M) (_ : nat i) (ia : app f i A) : borel A := by
    obtain ⟨ni,e⟩ := (ef _ _).mp ((app822 _ _ _).mp ia)
    obtain ⟨U,eu⟩ := (zf842 h.zf).sep d.C
      (fun t => ∀ a, ap V i a → i ≠ d.z → Data.rect a x t) (by fm)
    have ou : openCantor U := by
      refine ⟨fun _ p => (binary822 h _).mpr ((eu _).mp ((memDef _ _).mp p)).1,?_⟩
      intro t tu
      obtain ⟨tc,go⟩ := (eu _).mp ((memDef _ _).mp tu)
      by_cases zi : i = d.z
      · exact ⟨d.z,(zero822 h.zf).nat z,fun _ b _ => (memDef _ _).mpr ((eu _).mpr
          ⟨(binary822 h _).mp b,fun _ _ nz => (nz zi).elim⟩)⟩
      obtain ⟨a,⟨ra,va⟩,_⟩ := v.1.2 i ni
      obtain ⟨k,nk,inner⟩ := rectInterior h ra tc (go _ va zi)
      refine ⟨k,(nat822 h.zf _).mpr nk,?_⟩
      intro t' bt t't
      have tc' := (binary822 h _).mp bt
      exact (memDef _ _).mpr ((eu _).mpr ⟨tc',fun _ vb _ =>
        apUnique v.1 va vb ▸ inner _ tc' t't⟩)
    obtain ⟨D,bd,ed⟩ := zf_borel_complement z (ou.borel z)
    have eq : A = D := by
      apply h.zf.ext
      intro y
      have p := ed y
      simp only [memDef,binary822 h] at p
      exact (e _).trans ((and_congr_right fun yc =>
        not_congr ((and_iff_right yc).symm.trans (eu _).symm)).trans p.symm)
    exact eq.symm ▸ bd
  obtain ⟨W,bw,uw⟩ := zf_borel_union z seq bor
  obtain ⟨B,bb,eb⟩ := zf_borel_complement z bw
  have read : spec B (fun t => E t d.C ∧ ∀ i a, ap V i a → i ≠ d.z → Data.rect a x t) := by
    intro t
    refine (memDef _ _).symm.trans ((eb _).trans ?_)
    rw [binary822 h,uw]
    apply and_congr_right
    intro tc
    constructor
    · intro ok i a va nz
      have ni := (apTyped v.1.1 va).1
      obtain ⟨A,ia⟩ := ff.val ni
      by_contra fail
      exact ok ⟨i,A,(nat822 h.zf _).mpr ni,(app822 _ _ _).mpr ia,
        (memDef _ _).mpr ((((ef _ _).mp ia).2 _).mpr ⟨tc,fun all => fail (all _ va nz)⟩)⟩
    rintro go ⟨i,A,_,ia,ta⟩
    exact ((((ef _ _).mp ((app822 _ _ _).mp ia)).2 _).mp
      ((memDef _ _).mp ta)).2 (go i)
  obtain ⟨D,⟨dc,F,H,seq',nd,cov⟩,inside⟩ := c
  refine ⟨B,(bor822 h _).mp bb,⟨fun _ p => ((eb _).mp p).1,F,H,seq',nd,?_⟩,read⟩
  exact fun t bt nt => cov t bt (fun td => nt ((memDef _ _).mpr
    ((read _).mpr ⟨(binary822 h _).mp bt,inside _ ((memDef _ _).mp td)⟩)))

end IU846.Dense
