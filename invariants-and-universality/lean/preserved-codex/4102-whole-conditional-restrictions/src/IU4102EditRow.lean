import IU4102ActiveTests
import IU4102FreshClass
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o N X p u v e k i j l c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁
  h U₀ U D₀ D₂ P Q D A B Z n b d x s t y g M V₂ V₃ c₂ p₁ p₃ q₃ q₁ z₀ : V}
variable {priv₀ local₀ local₂ : Prop}
variable {Y T A' B' : V}

/-- A prescribed internal set of links on one successor row. -/
theorem editLinks (H : ZF V) (ki : succ k i) (raw : RawAddressData w a A)
    (test : V → V → Prop) (code : F) (s : Nat → V)
    (sat' : ∀ m t n, sat code (push n (push t (push m (push w s)))) ↔ test m n)
    (absent : i ∉ a → ∀ m n, ¬ test m n) :
    ∃ Y, RawAddressData w a Y ∧ OffSplit i A Y ∧
      ∀ m n, m ∈ w → n ∈ w → (LinkBit Y i m n ↔ test m n) := by
  by_cases ia : i ∈ a
  · obtain ⟨g,gg,read⟩ := codedGraph H (A := el w) (T := fun S => sub S w)
      ⟨w,fun _ => Iff.rfl⟩ (fun m S => ∀ t, t ∈ S ↔ t ∈ w ∧ test m t)
      (.all (iffF (.mem 0 1) (both (.mem 0 3) code))) (push w s)
      (by intros; simp only [sat,iffS,andS,sat',push]) (by
        intro m _
        obtain ⟨S,eq⟩ := sep H w (test m) code (push w (push m (push w s))) (fun n => sat' m w n)
        exact ⟨S,fun t ts => ((eq t).mp ts).1,fun T =>
          ⟨fun h => ext H fun t => (h t).trans (eq t).symm,fun h => h.symm ▸ eq⟩⟩)
    have fit : EntryFits w i g := ⟨fun v => (v k (succMem ki)).elim,fun _ => gg,
      fun h => (h.2 ⟨k,ki⟩).elim⟩
    obtain ⟨Y,make⟩ := changeAtExists H raw.family i g
    have ch := (make Y).mpr rfl
    have ry := changeAtTyped raw fit ch
    have yg := (ch.2 i g).mpr ⟨ia,.inl ⟨rfl,rfl⟩⟩
    refine ⟨Y,ry,fun _ ne => ch.elsewhere raw ne,?_⟩
    intro m n mw nw
    obtain ⟨S,ms⟩ := total gg mw
    refine ⟨?_,fun h => ⟨S,⟨g,yg,ms⟩,(((read _ _).mp ms).2 n).mpr ⟨nw,h⟩⟩⟩
    rintro ⟨T,mt,nt⟩
    exact ((((read _ _).mp ms).2 n).mp (ry.cellUnique mt ⟨g,yg,ms⟩ ▸ nt)).2
  exact ⟨A,raw,fun _ _ _ => Iff.rfl,fun m n _ _ =>
    iff_of_false (missingLink raw ia m n) (absent ia m n)⟩

theorem Near.via (bank : ColumnBank w a I z o e N)
    (rt : RawAddressData w a T) (first : Near w I z o N d D T)
    (last : Near w I z o N d T Y) : Near w I z o N d D Y := by
  intro q r m n x y qd pos mx my
  obtain ⟨_,ra,mw,_⟩ := pos.extent bank
  obtain ⟨t,mt⟩ := rt.cellAt ra mw
  have left := first q r m n x t qd pos mx mt
  have right := last q r m n t y qd pos mt my
  exact ⟨left.1.trans right.1,fun l u => (left.2 l u).trans (right.2 l u)⟩

theorem OffSplit.preserveNear (ki : succ k i)
    (rd : RawAddressData w a D) (ry : RawAddressData w a Y) (off : OffSplit i D Y)
    (eq : ∀ q m n, q ∈ d → CellPosition w I z o N q i m n →
      (LinkBit D i m n ↔ LinkBit Y i m n)) :
    Near w I z o N d D Y := by
  intro q r m n x y qd pos mx my
  by_cases ri : r = i
  · subst r
    have same := eq q m n qd pos
    refine ⟨(succBit ki x n).trans (Iff.trans ?_ (succBit ki y n).symm),
      fun li => (li.2 ⟨k,ki⟩).elim⟩
    constructor
    · intro tx
      obtain ⟨v,mv,tv⟩ := same.mp ⟨x,mx,tx⟩
      exact ry.cellUnique mv my ▸ tv
    intro ty
    obtain ⟨v,mv,tv⟩ := same.mpr ⟨y,my,ty⟩
    exact rd.cellUnique mv mx ▸ tv
  cases ry.cellUnique ((relReplace (off _ ri) _ _).mp mx) my
  exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩

#print axioms editLinks
#print axioms Near.via
#print axioms OffSplit.preserveNear
end IU4102.Native
