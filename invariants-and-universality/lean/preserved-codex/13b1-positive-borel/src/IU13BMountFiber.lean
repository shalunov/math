import IU13BMountElementary
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

def SkFiber (M : ZFCModel.{0}) (P n E i s A : M.obj) :=
  ∀ y, M.mem y A ↔ M.mem y P ∧ ∃ t, M.mem t E ∧ column M n P s t i ∧ M.atPair t i y

theorem skFiber_form (P n E i s A : Nat) :
    Uniform (fun M u => SkFiber M (u P) (u n) (u E) (u i) (u s) (u A)) := by
  unfold SkFiber
  repeat first | apply column_form | apply entryF | apply memF | apply SyntaxAll.cond | apply con | apply allF | apply exF

theorem skFiber_set (M : ZFCModel.{0}) (P n E i s : M.obj) :
    ∃ A, SkFiber M P n E i s A := by
  have form : Uniform (fun M u => ∃ t, M.mem t (u 1) ∧
      column M (u 2) (u 3) (u 4) t (u 5) ∧ M.atPair t (u 5) (u 0)) := by
    repeat first | apply column_form | apply entryF | apply memF | apply con | apply exF
  obtain ⟨φ,d⟩ := form
  exact M.cut P (push E (push n (push P (push s (M.env i))))) _ ⟨φ,d M⟩

def Chooses (M : ZFCModel.{0}) (P C : M.obj) :=
  ∀ A, M.sub A P → (∃ y, M.mem y A) → M.atPair C A (M.app C A) ∧ M.mem (M.app C A) A

theorem choose_set (M : ZFCModel.{0}) (P : M.obj) : ∃ C, (∃ U, M.Map C U P) ∧ Chooses M P C := by
  obtain ⟨U,u⟩ := M.cut (M.power P) (M.env P) (fun s => ∃ y, M.mem y (s 0)) (by sets16410)
  change ∀ A, M.mem A U ↔ M.mem A (M.power P) ∧ ∃ y, M.mem y A at u
  obtain ⟨R,r⟩ := M.relate U P (M.env P) (fun s => M.mem (s 1) (s 0)) (by sets16410)
  change M.Rel U P R (fun a y => M.mem y a) at r
  obtain ⟨C,h,c⟩ := select r (by
    intro a ha
    obtain ⟨p,y,z⟩ := (u _).mp ha
    exact ⟨y,(M.laws.power_spec _ _).mp p _ z,z⟩)
  refine ⟨C,⟨U,h⟩,fun a ap ne => ?_⟩
  have b := (u _).mpr ⟨(M.laws.power_spec _ _).mpr ap,ne⟩
  exact ⟨(h.2 _ b).2,c _ b⟩
end IU13B1.Neeman
