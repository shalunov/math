import FirstJump.ModelRecovery
import FirstJump.ScalarGraphReceiver
import FirstJump.ScalarContinuityReceiver

/-! Open sublevel keys for the model recovery and a single selected
family. A competing point on the strip is separated in scalar value. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.RecoveryInternal FirstJump.CompactInternal FirstJump.ModelRecovery
open FirstJump.Scalar.Internal (transform Strip Separated strip_exists random_nondyadic
  bit_interior trichotomy earlier_separated)
open FirstJump.SlackInternal (two)
open FirstJump.AttainmentInternal FirstJump.ReadbackInternal
open FirstJump.Coding.Internal (Majorant)
noncomputable section
namespace FirstJump.EstimateReceiver
universe u
variable {M : Model.{u}} {H : N M → Real M → N M → Fn M}
variable {D : Event M} {G : Cuts M} {Y : Real M} {l : N M}
set_option maxHeartbeats 2400000

def tag (ell p : N M) := cp ell p

def small (G : Cuts M) (ell p n q : N M) (x y : Real M) :=
  G (cp (tag ell p) (cp (cp n q) (cp 1 two))) x y

def Lower (G : Cuts M) (H : N M → Real M → N M → Fn M) (D : Event M) (Y : Real M) (l : N M) :=
  ∀ ell, Scalar.Internal.triple (1 : N M) ≤ ell → ∀ X k x z, Strip ell z →
    Covers G (tag ell (Cyl X k)) x z (Cyl X k) (Cyl Y l) (target H D transform x z)

def Exterior (G : Cuts M) :=
  ∀ ell, Scalar.Internal.triple (1 : N M) ≤ ell →
    ∀ X k x y, ¬Strip ell y → ∀ n q, small G ell (Cyl X k) n q x y

def Separation (G : Cuts M) :=
  ∀ ell, Scalar.Internal.triple (1 : N M) ≤ ell →
    ∀ X k x y z, Strip ell y → Strip ell z → (Separated y z ∨ Separated z y) →
      ∃ n, ∀ q, HitInternal.Matches (fun r => transform r z) q →
        small G ell (Cyl X k) n q x y

theorem to_cuts (lower : Lower G H D Y l) (out : Exterior G) (sep : Separation G) :
    ∀ x z, MartinLof x z → ∀ X k, ∃ i,
      Covers G i x z (Cyl X k) (Cyl Y l) (target H D transform x z) ∧
      Separates G i x z (fun r => transform r z) := by
  intro x z r X k
  have nd := random_nondyadic r
  obtain ⟨ell,u,v⟩ := strip_exists (bit_interior nd)
  refine ⟨_,lower ell u X k x z v,fun y ne => ?_⟩
  by_cases mem : Strip ell y
  · apply sep ell u X k x y z mem v
    rcases (trichotomy y z).resolve_left ne with lt|gt
    · exact Or.inl (earlier_separated lt (.inr nd))
    exact Or.inr (earlier_separated gt (.inl nd))
  exact ⟨0,fun q _ => out ell u X k x y mem 0 q⟩

variable {F : Real M → M.obj} {L P : Real M → Real M → Prop}
variable {t y : Real M → Real M} {a : N M}

/-- Recovery from the precise upstream interfaces. -/
theorem recover (ad : AD M) (map : DegreeMap F) (dom : OnCone (Internal.Above F))
    (add : Adjoins F) (grid : Majorant H)
    (dl : PredicateInModel L) (cl : Compact (fun X _ z => L X z))
    (min : OnCone (fun b => Least (L b) (t b) ∧ MartinLof b (t b)))
    (eq : OnCone (fun b => degree (y b) = degree b))
    (dp : PredicateInModel P) (choice : ∀ b, ∃ u, F (y b) = degree u ∧ P b u)
    (rows : Rows P a Y l t (fun n b s => D n b s (t b)))
    (dg : Defined G) (op : OpenCuts G)
    (lower : Lower G H D Y l) (out : Exterior G) (sep : Separation G) :
    OnCone (Internal.AboveJump F) :=
  recover_cone (J:=ScalarGraphReceiver.rel) (T:=transform) ad map dom add grid dl cl min eq
    dp choice rows (ScalarGraphReceiver.in_model M) (ScalarGraphReceiver.compact M)
    ScalarGraphReceiver.order ScalarGraphReceiver.pre ScalarGraphReceiver.unique
    ScalarContinuityReceiver.dt ScalarContinuityReceiver.ct dg op (to_cuts lower out sep)

end FirstJump.EstimateReceiver
