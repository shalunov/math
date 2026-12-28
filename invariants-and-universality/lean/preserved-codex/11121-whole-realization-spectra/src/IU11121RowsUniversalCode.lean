import IU11121RowsFullCondition
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}

open IU16410.CohenRealization

/-- One formula, common to all normalized models, including every generic extension. -/
def UniversalCode (P : ∀ M : ZFCModel.{0}, (ℕ → M.obj) → Prop) :=
  ∃ φ : Formula, ∀ (M : ZFCModel.{0}), StandardApp M → ∀ s, φ.holds M.mem s ↔ P M s

namespace UniversalCode
variable {P Q : ∀ M : ZFCModel.{0}, (ℕ → M.obj) → Prop}
variable {R : ∀ M : ZFCModel.{0}, (ℕ → M.obj) → M.obj → Prop}

theorem atom (i j : Nat) : UniversalCode (fun M s => M.mem (s i) (s j)) :=
  ⟨.mem i j,fun _ _ _ => Iff.rfl⟩
theorem equal (i j : Nat) : UniversalCode (fun _ s => s i = s j) :=
  ⟨.eq i j,fun _ _ _ => Iff.rfl⟩
theorem imp (hp : UniversalCode P) (hq : UniversalCode Q) :
    UniversalCode (fun M s => P M s → Q M s) := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  exact ⟨.imp p q, fun M h s => imp_congr (hp M h s) (hq M h s)⟩
theorem neg (hp : UniversalCode P) : UniversalCode (fun M s => ¬ P M s) :=
  hp.imp (Q := fun _ _ => False) ⟨.bot,fun _ _ _ => Iff.rfl⟩
theorem congr (hp : UniversalCode P) (he : ∀ M, StandardApp M → ∀ s, P M s ↔ Q M s) :
    UniversalCode Q := by
  obtain ⟨p,hp⟩ := hp
  exact ⟨p,fun M h s => (hp M h s).trans (he M h s)⟩
theorem both (hp : UniversalCode P) (hq : UniversalCode Q) :
    UniversalCode (fun M s => P M s ∧ Q M s) := by
  apply (hp.imp hq.neg).neg.congr
  intro M _ s
  exact ⟨fun h => ⟨Classical.byContradiction (fun n => h fun p _ => n p),
    Classical.byContradiction (fun n => h fun _ => n)⟩, fun h k => k h.1 h.2⟩
theorem either (hp : UniversalCode P) (hq : UniversalCode Q) :
    UniversalCode (fun M s => P M s ∨ Q M s) := by
  apply (hp.neg.imp hq).congr
  intro M _ s
  exact ⟨fun h => (Classical.em (P M s)).elim Or.inl (fun n => .inr (h n)),
    fun h n => h.elim (fun p => (n p).elim) id⟩
theorem iff (hp : UniversalCode P) (hq : UniversalCode Q) :
    UniversalCode (fun M s => P M s ↔ Q M s) :=
  ((hp.imp hq).both (hq.imp hp)).congr fun _ _ _ =>
    ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
theorem every (h : UniversalCode (fun M s => R M (fun i => s (i+1)) (s 0))) :
    UniversalCode (fun M s => ∀ x, R M s x) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨.all p,fun M std s => forall_congr' fun x => hp M std (push x s)⟩
theorem some (h : UniversalCode (fun M s => R M (fun i => s (i+1)) (s 0))) :
    UniversalCode (fun M s => ∃ x, R M s x) := by
  apply (every (R := fun M s x => ¬R M s x) h.neg).neg.congr
  intro _ _ _
  exact ⟨fun n => Classical.byContradiction fun no => n fun x hx => no ⟨x,hx⟩,
    fun ⟨x,hx⟩ n => n x hx⟩

theorem entry (f i j : ℕ) : UniversalCode (fun M s => M.atPair (s f) (s i) (s j)) :=
  ⟨Forcing.Syntax.entry f i j, fun M _ s =>
    Forcing.Syntax.holds_entry M.toSets s M.laws f i j⟩

theorem pair (i j k : ℕ) : UniversalCode (fun M s => s i = M.ordered (s j) (s k)) :=
  ⟨Forcing.Syntax.ordered j k i, fun M _ s =>
    Forcing.Syntax.holds_ordered M.toSets s M.laws j k i⟩

macro "univBase11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.atom | apply UniversalCode.equal |
    apply UniversalCode.entry | apply UniversalCode.pair | apply UniversalCode.both |
    apply UniversalCode.either | apply UniversalCode.iff | apply UniversalCode.neg |
    apply UniversalCode.imp | apply UniversalCode.some | apply UniversalCode.every)

theorem subset (i j : ℕ) : UniversalCode (fun M s => M.sub (s i) (s j)) := by
  unfold Sets.sub
  univBase11121

theorem app (i f x : ℕ) : UniversalCode (fun M s => s i = M.app (s f) (s x)) := by
  have h : UniversalCode (fun M s =>
    (M.atPair (s f) (s x) (s i) ∧ ∀ z, M.atPair (s f) (s x) z → z = s i) ∨
    ((∀ z, ¬ M.mem z (s i)) ∧ ¬ ∃! y, M.atPair (s f) (s x) y)) := by
    unfold ExistsUnique
    univBase11121
  apply h.congr
  intro M std s
  constructor
  · rintro (a|⟨m,n⟩)
    · exact (M.laws.application _ _ _ a.1 a.2).symm
    exact (M.laws.ext _ _ fun z => iff_of_false (m z) (M.laws.empty_spec z)).trans
      (std _ _ n).symm
  · intro e
    by_cases u : ∃! y, M.atPair (s f) (s x) y
    · obtain ⟨y,hy,q⟩ := u
      exact .inl ((e.trans (M.laws.application _ _ _ hy q)).symm ▸ And.intro hy q)
    · exact .inr ⟨fun z => (e.trans (std _ _ u)).symm ▸ M.laws.empty_spec z,u⟩
end UniversalCode

end
end IU11121.Spectra.FreshRows
