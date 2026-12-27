import OptDomain824
import PlayCode824
import I8111ClassDC
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU824Pick
open Classical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {x y : Γ → Real M}

open IU8111DC.Packed Brief824.Degree
theorem dc_of_choice (ac : Brief824.Relative.choice M.toSets) : DC M := by
  intro X R z x hx
  obtain ⟨G,e,b,h⟩ := IU8111DC.TreeGame.Challenge.Internal.class_dc ac
    (P:=fun i => M.mem i X) (R:=M.atPair R)
    (fun i => i.mem (V.const X)) (fun i j => (i.ord j).mem (V.const R)) hx
    (fun y m => by obtain ⟨v,l,u⟩ := z y m; exact ⟨v,u,l⟩)
  exact ⟨G,⟨e,fun n => (h n).1⟩,b,fun n => (h n).2⟩

variable {D : Sets.{u}} (h : Brief824.ZF D)

open Brief824.Relative
include h

theorem selection_budget (z : choice D) {p : D.obj} (cp : Brief824.code D p)
    (k : D.obj) (nk : Brief824.nat D k) :
    ∃ q f V, Brief824.code D q ∧ Brief824.codedMap D f ∧ smallOpen D V k ∧
      ∀ x, Brief824.real D x →
        ((∃ y, Brief824.real D y ∧ Brief824.I D p y x) → event D q x ∨ openCover D V x) ∧
        (event D q x → Brief824.I D p (D.app f x) x) := by
  have dc := dc_of_choice (M:=modelOf h) z
  obtain ⟨r,d⟩ := play_code h dc cp
  exact select_off_open (P:=Brief824.I D p) h (dc_choice dc) d ⟨k,nk⟩

theorem positive_piece (z : choice D) {p : D.obj} (cp : Brief824.code D p)
    (l : positive D (fun r => ∃ x, Brief824.real D x ∧ Brief824.I D p x r)) :
    selectsOn D (Brief824.I D p) := by
  apply Classical.byContradiction
  intro no
  apply l
  intro k nk
  obtain ⟨q,f,V,c,m,t,g⟩ := selection_budget h z cp _ (h.succ_nat nk)
  have y : coinNull D (event D q) := not_not.mp fun ne =>
    no ⟨q,f,⟨c,ne⟩,m,fun x rx => (g x rx).2⟩
  obtain ⟨U,u,b⟩ := y _ (h.succ_nat nk)
  refine ⟨cup D U V,?_,?_⟩
  · intro n nn
    obtain ⟨A,a,w⟩ := u n nn
    obtain ⟨B,b',r⟩ := t n nn
    refine ⟨_,?_,packs_union h z nk nn w r⟩
    rintro s ⟨v,i,j,o,e⟩
    exact (cup_ok h ..).mpr (((cup_ok h ..).mp o).imp (fun d => a s ⟨v,i,j,d,e⟩)
      (fun d => b' s ⟨v,i,j,d,e⟩))
  · intro x rx d
    rcases (g x rx).1 d with v|⟨i,j,e,w⟩
    · obtain ⟨i,j,e,w⟩ := b x rx v
      exact ⟨i,j,(cup_ok h ..).mpr (.inl e),w⟩
    exact ⟨i,j,(cup_ok h ..).mpr (.inr e),w⟩
end IU824Pick
