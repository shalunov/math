import FirstJump.InternalCore
import RR.ModelCubeRank
import J821Thin

/-! Model-relative reading of the four assertions. All approximants,
indices and null covers are internal. The dyadic approximant a(s) stands
for hi(a(s)) / 2^lo(a(s)). Its upper bound at prefix n is
(rank(m,n)+1) / 2^n. The final inequality asks for a value within
2^(-n) of the lower endpoint from below. These bounds squeeze the
increasing sequence to the binary scalar. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Cubical (rank)
noncomputable section
namespace FirstJump.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500

def LeftCE (x m : Real M) :=
  ∃ a : Fn M, Computes (bit x) a ∧
    (∀ s t, s ≤ t → stretch (hi (a s)) (lo (a t)) ≤ stretch (hi (a t)) (lo (a s))) ∧
    (∀ s n, stretch (hi (a s)) n ≤ stretch (S (rank m n)) (lo (a s))) ∧
    ∀ n, ∃ s, stretch (rank m n) (lo (a s)) ≤
      plus (stretch (hi (a s)) n) (pow (lo (a s)))

def TwoOpens (x y m : Real M) :=
  ∃ (a b : Fn M) (V W : Real M), Computes (bit y) a ∧ Enumerates a V ∧
    Computes (bit (jump x)) b ∧ Enumerates b W ∧ Budget W ∧
    ∀ j, OpenAt V j m ∧ ∀ k, Thin (fun r => OpenAt V j r ∧ ¬ OpenAt W j r) k

def Tested (F : Real M → M.obj) (x : Real M) :=
  ∃ y m : Real M, F x = degree y ∧ MartinLof x m ∧ LeftCE x m ∧ TwoOpens x y m

def Criteria (F : Real M → M.obj) : Prop :=
  (OnCone (AboveJump F) ↔ Cofinal (Shared F)) ∧
  (Cofinal (Shared F) ↔ Cofinal (Nonbase F)) ∧
  (Cofinal (Nonbase F) ↔ Cofinal (Tested F))

def ADTheorem : Prop :=
  ∀ M : Model.{u}, AD M → DC M → ∀ F : Real M → M.obj,
    DegreeMap F → OnCone (Above F) → Criteria F

def IntervalConclusion (F : Real M → M.obj) : Prop :=
  OnCone (fun x => F x = degree x) ∨ OnCone (fun x => F x = degree (jump x))

def ADInterval : Prop :=
  ∀ M : Model.{u}, AD M → DC M → ∀ F : Real M → M.obj,
    DegreeMap F → OnCone (Interval F) → IntervalConclusion F

theorem BothPrograms.to_test {x y m : Real M} (p : BothPrograms x y m) :
    TwoOpens x y m := by
  obtain ⟨a,b,V,W,ha,e,hb,g,w,h⟩ := p
  refine ⟨a,b,V,W,ha,e,hb,g,w,fun j => ⟨(h j).1,fun k => ⟨W,?_,?_⟩⟩⟩
  · apply (bound_iff W k).mpr
    intro n
    have z := w k n
    rw [stretch_s] at z
    exact ll (leP _ _) z
  exact fun r hr => False.elim (hr.2 ((h j).2 r hr.1))

theorem nonbase_tested {F : Real M → M.obj} {x m : Real M}
    (n : Nonbase F x) (a : Above F x) (rm : MartinLof x m)
    (lc : LeftCE x m) (u : TLe (jump x) (join x m)) : Tested F x := by
  obtain ⟨y,v,g⟩ := nonbase_to_programs n a u
  exact ⟨y,m,v,rm,lc,g.to_test⟩

end FirstJump.Internal
