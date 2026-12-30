import RR.ModelInner
import RR.ModelSlice
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open Reading
variable {P : Real M → Prop} {b : N M} {U : Real M}

/-- Arbitrarily small fair-open covers, at every precision in M. -/
def AE (P : Real M → Prop) := ∀ k, Thin (fun x => ¬ P x) k

theorem AE.mono {Q : Real M → Prop} (h : AE P) (e : ∀ x, P x → Q x) : AE Q :=
  fun k => (h k).sub (fun x q p => q (e x p))

theorem AE.both {Q : Real M → Prop} (h : AE P) (g : AE Q) :
    AE (fun x => P x ∧ Q x) := by
  intro k
  apply ((h (S k)).either (g (S k))).sub
  intro x t
  by_cases e : P x
  · exact .inr fun q => t ⟨e,q⟩
  exact .inl e

theorem AE.exists_mem (h : AE P) : ∃ x, P x := by
  apply Classical.byContradiction
  intro g
  exact not_thin_univ M ((h 1).sub fun x _ p => g ⟨x,p⟩)

theorem cap_thin (u : Cap U b 1) : Thin (OpenAt U 0) b := by
  obtain ⟨B,t⟩ := mark_set (fun _ w => Mark U 0 w)
    (markD (RV.const _) (Num.const _) (Num.norm (V.root M)).hi)
  refine ⟨B,(bound_iff _ _).mpr ?_,fun x ⟨w,a,g⟩ => ⟨w,(t _ _).mpr a,g⟩⟩
  intro n
  have e : Hit B b n = Hit U 0 n := by funext v; simp only [Hit,t]
  rw [charge,e]; exact u n

theorem random_ae (X : Real M) : AE (MartinLof X) := by
  intro k
  obtain ⟨V,v,t⟩ := Oracle.cover X k
  exact (cap_thin v).sub t

theorem gap_of_positive (h : ¬Thin (fun x => ¬OpenAt U 0 x) b) :
    ∃ k, k < pow b ∧ Cap U b k := by
  obtain ⟨k,e⟩ := apart (Sle.mpr (pow_pos b))
  refine ⟨k,by rw [e,sp,zp]; exact next _,?_⟩
  intro n
  have l : pow n ≤ stretch (size (leftIn U n) n) b :=
    le_of_lt ((total _ _).resolve_left fun v => h (closed_thin v))
  have j : pow n = plus (size (leftIn U n) n) (charge U 0 n) := by
    have f : size (universeSet (M:=M)) n = pow n := by
      unfold size
      rw [show slice (universeSet (M:=M)) n = Level n from by
        funext v; exact propext ⟨fun ⟨x,w,_⟩ => ⟨x,w⟩,fun ⟨x,w⟩ => ⟨x,w,trivial⟩⟩]
      exact (level_count n).value
    rw [← f]
    apply size_add (leftR _ _) (stageR _ _ _) (leftL _ _)
    · exact fun _ u v => u v
    exact fun x => ⟨fun _ => or_iff_not_imp_left.mpr not_not.mp,fun _ => trivial⟩
  have t := congrArg (fun v => stretch v b) j
  change stretch (pow n) b = stretch (plus _ _) b at t
  rw [scaled_pow,e,stretch_add,stretch_add] at t
  apply drop_add (a:=pow n)
  exact ll (sum_mono l (refl _)) (.inl t.symm)

/-- The conull degree saturation here follows from the monograph's
internal recurrence theorem. Its oracle is fixed separately for each P. -/
theorem saturate (ad : AD M) (d : Region M P) (h : Positive P) :
    ∃ V, ∀ x, MartinLof V x → ∃ y, degree x = degree y ∧ P y := by
  obtain ⟨k,v⟩ := h
  have e : ∃ U, (∀ x, ¬OpenAt U 0 x → P x) ∧ ¬ Thin (fun x => ¬OpenAt U 0 x) (S k) := by
    apply Classical.byContradiction
    intro g
    exact v (from_closed ad d fun U u => not_not.mp fun w => g ⟨U,u,w⟩)
  obtain ⟨U,u,p⟩ := e
  obtain ⟨i,l,a⟩ := gap_of_positive p
  obtain ⟨V,_,c,f⟩ := canonical_open U
  have t : Cap V (S k) i := cap_mono (fun r => (c r).mp) a
  refine ⟨V,fun x r => ?_⟩
  obtain ⟨n,g⟩ := Exit.positive_closed_recurrence (TLe.refl _) l t r
  have j := Exit.tail_same x n
  exact ⟨_,(degree_eq _ _).mpr ⟨j.2,j.1⟩,u _ ((f _).mp g)⟩

end FirstJump.Internal.Shifted
