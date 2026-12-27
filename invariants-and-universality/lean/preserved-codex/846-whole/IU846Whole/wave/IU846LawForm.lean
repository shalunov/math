import IU846Indicators
import IU822RealizePayoffs
import IU822Diagonal
import IU822RealChoice

/-! Transport of the defining predicates for the two zero-one laws.
All quantified parameters are elements of the original reduct. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal IU822Internal.DiagProb
open IU842 (Coord D)
namespace IU846.Laws
universe u
variable {M : Type u} [Language.graph.Structure M] {α : Type}

section
variable [Nonempty M]

theorem formabove {x y : (α → M) → M} (hx : Coord x) (hy : Coord y) :
    D (fun v => above (x v) (y v)) := by
  obtain ⟨ix,ax,ex⟩ := Machine.slot hx 2 0 (Classical.arbitrary M)
  obtain ⟨iy,ay,ey⟩ := Machine.slot hy 2 1 (Classical.arbitrary M)
  let p : Fin 2 → M := ![ax,ay]
  obtain ⟨φ,e⟩ := Code.dabove (M := M) ix iy
  refine ⟨2,p,φ,fun v => ?_⟩
  dsimp only
  rw [ex v p rfl,ey v p rfl]
  exact (e (Sum.elim v p)).symm

theorem formturingLe {x y : (α → M) → M} (hx : Coord x) (hy : Coord y) :
    D (fun v => turingLe (x v) (y v)) := by
  obtain ⟨ix,ax,ex⟩ := Machine.slot hx 2 0 (Classical.arbitrary M)
  obtain ⟨iy,ay,ey⟩ := Machine.slot hy 2 1 (Classical.arbitrary M)
  let p : Fin 2 → M := ![ax,ay]
  obtain ⟨φ,e⟩ := Code.dturingLe (M := M) ix iy
  refine ⟨2,p,φ,fun v => ?_⟩
  dsimp only
  rw [ex v p rfl,ey v p rfl]
  exact (e (Sum.elim v p)).symm

theorem formcomeager {x : (α → M) → M} (hx : Coord x) :
    D (fun v => comeager (x v)) := by
  obtain ⟨ix,ax,ex⟩ := Machine.slot hx 1 0 (Classical.arbitrary M)
  let p : Fin 1 → M := ![ax]
  obtain ⟨φ,e⟩ := Code.dcomeager (M := M) ix
  refine ⟨1,p,φ,fun v => ?_⟩
  dsimp only
  rw [ex v p rfl]
  exact (e (Sum.elim v p)).symm

theorem formagrees {x y z : (α → M) → M} (hx : Coord x) (hy : Coord y) (hz : Coord z) :
    D (fun v => agrees (x v) (y v) (z v)) := by
  obtain ⟨ix,ax,ex⟩ := Machine.slot hx 3 0 (Classical.arbitrary M)
  obtain ⟨iy,ay,ey⟩ := Machine.slot hy 3 1 (Classical.arbitrary M)
  obtain ⟨iz,az,ez⟩ := Machine.slot hz 3 2 (Classical.arbitrary M)
  let p : Fin 3 → M := ![ax,ay,az]
  obtain ⟨φ,e⟩ := Code.dagrees (M := M) ix iy iz
  refine ⟨3,p,φ,fun v => ?_⟩
  dsimp only
  rw [ex v p rfl,ey v p rfl,ez v p rfl]
  exact (e (Sum.elim v p)).symm

theorem formnowhereDense {x : (α → M) → M} (hx : Coord x) :
    D (fun v => nowhereDense (x v)) := by
  obtain ⟨ix,ax,ex⟩ := Machine.slot hx 1 0 (Classical.arbitrary M)
  let p : Fin 1 → M := ![ax]
  obtain ⟨φ,e⟩ := Code.dnowhereDense (M := M) ix
  refine ⟨1,p,φ,fun v => ?_⟩
  dsimp only
  rw [ex v p rfl]
  exact (e (Sum.elim v p)).symm

theorem formdenseOpen {x : (α → M) → M} (hx : Coord x) :
    D (fun v => denseOpen (x v)) := by
  obtain ⟨ix,ax,ex⟩ := Machine.slot hx 1 0 (Classical.arbitrary M)
  let p : Fin 1 → M := ![ax]
  obtain ⟨φ,e⟩ := Code.ddenseOpen (M := M) ix
  refine ⟨1,p,φ,fun v => ?_⟩
  dsimp only
  rw [ex v p rfl]
  exact (e (Sum.elim v p)).symm


end

macro "lfm" : tactic =>
  `(tactic| (first | unfold IU842.D₁ | unfold IU842.D₂ | skip
             repeat' first | apply IU842.Coord.arg | apply IU842.Coord.par | apply IU842.D.mem |
               apply formabove | apply formturingLe | apply formcomeager | apply formagrees |
               apply formnowhereDense | apply formdenseOpen | apply Machine.formMem |
               apply IU842.D.eq | apply Machine.formnat | apply Machine.formApp |
               apply Machine.formpairCode | apply IU842.D.and | apply IU842.D.or |
               apply IU842.D.iff | apply IU842.D.not | apply IU842.D.imp | apply IU842.D.all |
               apply IU842.D.ex | apply IU842.D.unique))

def cone (d : Data M) (a : M) :=
  ∃ r, E r d.C ∧ ∀ y, E y d.Y → above y r → E y a

def residual (d : Data M) (a : M) :=
  ∃ B, spec B (fun t => ∃ y, ap d.q t y ∧ E y a) ∧ comeager B

variable {d : Data M} {K : M}

theorem coneForm (d : Data M) : IU842.D₁ (cone d) := by
  have : Nonempty M := ⟨d.z⟩
  lfm

theorem residualForm (d : Data M) : IU842.D₁ (residual d) := by
  have : Nonempty M := ⟨d.z⟩
  lfm

theorem realChoice (h : d.Inputs K) {R : M → M → Prop}
    (dr : IU842.D₂ R) (total : ∀ i, d.N i → ∃ r, E r d.C ∧ R i r) :
    ∃ f, fn d.N (el d.C) f ∧ ∀ i r, ap f i r → R i r := by
  obtain ⟨A,_,e⟩ := (zf842 h.zf).relSet d.w d.C R dr
  have ht : ∀ i, nat i → ∃ r, binary r ∧ app A i r := by
    intro i ni
    have n := (nat822 h.zf _).mp ni
    obtain ⟨r,rc,ir⟩ := total _ n
    exact ⟨r,(binary822 h _).mpr rc,(app822 _ _ _).mpr ((e _ _).mpr ⟨n,rc,ir⟩)⟩
  obtain ⟨f,w,C,ow,bc,g,read⟩ := ad_realChoice (zf822 h.zf) (ad822 h.zf h.ad) ht
  obtain rfl := zf_omega_unique (zf822 h.zf) ow (omega822 h.zf)
  have eq : C = d.C := h.zf.ext _ _ fun x =>
    (memDef x C).symm.trans ((bc _).trans (binary822 h _))
  subst C
  exact ⟨f,(graph822 _ _ _).mp g,fun i r ir => ((e _ _).mp
    ((app822 _ _ _).mp (read _ _ ((app822 _ _ _).mpr ir)))).2.2⟩

end IU846.Laws
