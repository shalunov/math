import Predecessor.ModelPrograms

/-! A single model-coded sequence of dense open sets suffices for every
relative program and every level, including the internal program codes. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal.Shifted (AE NearFull dense_cylinder random_ae)
open FirstJump.Prescribed.Internal (OneGeneric)
noncomputable section
namespace LeastPred.Internal
open Classical Computes
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A G R V Z X Y : Real M} {i j k e w : N M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800

open FirstJump.Prescribed.Internal (Meets repeatPC native_open)

theorem meet_open (g : OneGeneric A G) {p : Fn M} {B : Real M}
    (d : Computes (bit A) p) (h : Enumerates p B)
    (s : ∀ n, ∃ X, Agree G X n ∧ OpenAt B j X) : OpenAt B j G := by
  rcases g p B d h j with v|⟨n,k⟩
  · exact v
  obtain ⟨x,l,t⟩ := s n
  exact (k x l t).elim

theorem meet_prefix (g : OneGeneric A G) {P : N M → Prop} (e : Check (bit A) P)
    (s : ∀ w, InCyl G w → ∃ X, InCyl X w ∧ Meets P X) : Meets P G := by
  obtain ⟨B,h⟩ := represents (repeatPC e).1
  apply (native_open h G 0).mp
  apply meet_open g (repeatPC e) h
  intro n
  obtain ⟨x,l,t⟩ := s (Cyl G n) (own G n)
  exact ⟨x,agreeCyl l,(native_open h x 0).mpr t⟩

/-- Simultaneous bank for all relative enumerations. -/
theorem open_bank (A : Real M) : ∃ B : Real M, ∀ p W, Computes (bit A) p →
    Enumerates p W → ∀ j, ∃ i, ∀ x, OpenAt W j x ↔ OpenAt B i x := by
  let F := fun (i w : N M) => ∃ t, Finite.Out A (lo i) (cp (hi i) t) (cp 1 w)
  have d : D (base M) (fun z => F (lo (asN M z)) (hi (asN M z))) := by
    apply D.exN
    let i := (Num.norm (V.root M)).up
    exact Program.evalD (RV.const A) i.lo.lo (i.lo.hi.cp (Num.norm (V.last _)))
      ((Num.const 1).cp i.hi)
  obtain ⟨B,b⟩ := mark_set F d
  refine ⟨B,fun p W t h j => ?_⟩
  obtain ⟨e,r⟩ := Finite.compile t
  refine ⟨cp e j,fun x => ?_⟩
  unfold Finite.Implements at r
  unfold Enumerates at h
  simp only [OpenAt,b,F,lo_cp,hi_cp,r,h]

theorem generic_residual (A : Real M) :
    ∃ B : Real M, Dense B ∧ ∀ G, AllOpen B G → OneGeneric A G := by
  obtain ⟨U,t⟩ := open_bank A
  let avoid := fun i w => ∀ x : Real M, InCyl x w → ¬OpenAt U i x
  let P := fun i w => Mark U i w ∨ avoid i w
  have d : D (base M) (fun z => P (lo (asN M z)) (hi (asN M z))) := by
    let j := Num.norm (V.root M)
    apply D.or (markD (RV.const U) j.lo j.hi)
    apply allR
    let x := RV.view (V.last (base M))
    exact (inCylD x j.hi.up).imp (openD (RV.const U) j.lo.up x).neg
  obtain ⟨B,b⟩ := mark_set P d
  refine ⟨B,?_,?_⟩
  · intro i w
    by_cases u : avoid i w
    · exact ⟨_,sample_mem w,w,(b _ _).mpr (.inr u),sample_mem w⟩
    apply byContradiction
    intro q
    apply u
    rintro x a ⟨m,h,l⟩
    exact q ⟨x,a,m,(b _ _).mpr (.inl h),l⟩
  intro G g p W u l j
  obtain ⟨i,s⟩ := t p W u l j
  obtain ⟨w,h,r⟩ := g i
  rcases (b i w).mp h with v|v
  · exact .inl ((s _).mpr ⟨w,v,r⟩)
  exact .inr ⟨lo w,fun x d q => v x (r.transfer d) ((s x).mp q)⟩

end LeastPred.Internal
