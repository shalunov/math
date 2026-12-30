import FirstJump.Majorants.Definable
import FirstJump.Majorants.FiberBounds
/-! Internal weak majorants. The theorem takes a marked joint open tape and
a pointwise cap on its u sections. All its quantifiers over numbers, tapes,
finite partitions, tests and denominators refer to M. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Consumer Chart Rounding Energy Cubical
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {X Y : Γ → Real M}
variable {m n x y z w a c h d l r s t p q : N M} {E b U Z α β : Real M} {f g : Fn M}

variable {lev : Fn M}

/-- The clopen representatives are the prefix means rounded down at p.
Every signed L² test is handled in the dyadic Cauchy completion. -/
structure Conclusion (E : Real M) (lev : Fn M) (b : Real M) (g : Fn M) : Prop where
  chart : Coordinates (Chart.record g)
  means : L2.ConditionalMeans g
  weak : L2.WeakAt g
  representative : Field (fun x => (Chart.record (limit g x)).v)
  range : ∀ x, Brackets (limit g x) ∧ Cube (limit g x)
  ae : ∃ B, Small B ∧ ∀ x, ¬AllOpen B x → Converges g x
  l2 : ∀ h k, ∃ n, ∀ i j, n ≤ i → n ≤ j → ∀ p, S (S (S (S k))) ≤ p →
    ∀ {m : N M} (c : Listing.Lottery.Coins m), i ≤ c.width → j ≤ c.width →
      stretch (Listing.Lottery.Shift.Energy.norm c (L2.approx g h i p) (L2.approx g h j p)) k ≤ L2.unit m p
  root : ∀ h, Upper g (slot h (Listing.blank M) 0) 1 (lev h)
  bound : ∀ h n x, Lower (limit g x) h (size (Fiber E b (Chart.record g) h n x) n) n
  joint : ∀ h, Thin (fun x => Event E b (Chart.record g) h (pairPart x) (seedPart x)) (lev h)
  fixed : ∀ h m, Thin (fun y => Event E b (Chart.record g) h (join m (pairPart y)) (seedPart y)) (lev h)
  strict : ∀ h x a q, Above E b (Chart.record g) h x a q →
    BoundAt (Chart.record (limit g x)) (coordinate h) 1 a q

theorem conclusion (ad : AD M) (t : Trim E lev) (v : Family E lev b g) :
    Conclusion E lev b g := by
  obtain ⟨B,s,c⟩ := small_exception ad v.valid v.coherent v.cube
  exact ⟨coordinates v.valid,L2.conditional_means v.valid v.coherent,
    L2.weak_continuity v.valid v.coherent v.cube,limit_field v.valid.inside,
    fun x => ⟨limit_brackets v.valid v.cube x,limit_cube v.valid.inside v.cube x⟩,
    ⟨B,s,fun x r => converges v.valid.inside v.cube (c x r)⟩,
    L2.strong_cauchy ad v.valid v.coherent v.cube,v.root,
    dominates_everywhere v,joint_thin t b v.valid v.cube,
    fixed_m_thin t b v.valid v.cube,fun _ x _ _ => bound_above v x⟩

/-- Internal version of Lemma major. AD is used for the common null cover
and the convergence-in-measure step. This construction needs no further DC
instance and in particular no standardness hypothesis. -/
theorem major (ad : AD M) (e : Inside lev) (t : Trim E lev) :
    (∃ L, Presents L E lev) ∧ IsClosed (Family E lev) ∧
    (∀ b, ∃ g, Family E lev b g) ∧ (∀ b g, Family E lev b g → Conclusion E lev b g) := by
  refine ⟨represents E e,family_closed _ _,?_,fun _ _ v => conclusion ad t v⟩
  intro b
  obtain ⟨g,v,_⟩ := section_nonempty (budget_of_trim t) b
  exact ⟨g,v⟩

theorem major_open (ad : AD M) (e : Inside lev) (t : OpenTrim E lev) :
    (∃ L, Presents L E lev) ∧ IsClosed (Family E lev) ∧
    (∀ b, ∃ g, Family E lev b g) ∧ (∀ b g, Family E lev b g → Conclusion E lev b g) :=
  major ad e ((trim_iff _ _).mpr t)

end FirstJump.Majorants.Internal
