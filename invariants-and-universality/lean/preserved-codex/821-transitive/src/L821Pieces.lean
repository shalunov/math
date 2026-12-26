import L821Tree

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z} {z : ZFModel M}

variable {X Y W : Type} [GameData M X] [GameData M Y] [GameData M W]
open InvariantsUniversality.Chapter8.ClassHitTests
open scoped ENNReal

abbrev Piece (M : Z) := Marked M Word × Marked M (ℕ × Word)
def omitSet (c : Piece M) := basicOpen c.1.val
def onSet (c : Piece M) := (omitSet c)ᶜ
def yesSet (c : Piece M) (n : ℕ) := basicOpen fun w => c.2.val (n,w)

def Works (R : Z) (c : Piece M) : Prop :=
  ∀ x : IC M, x.val ∈ onSet c →
    ∃ y : IC M, holds R x.val y.val ∧ ∀ n, y.val n = true ↔ x.val ∈ yesSet c n

theorem IFun.omitted {f : X → Piece M} {x : X → IC M}
    (a : IFun z f) (b : IFun z x) :
    IPred z (fun t => (x t).val ∈ omitSet (f t)) := a.app1.openSet b

theorem IFun.yes {f : X → Piece M} {x : X → IC M} {n : X → ℕ}
    (a : IFun z f) (b : IFun z x) (e : IFun z n) :
    IPred z (fun t => (x t).val ∈ yesSet (f t) (n t)) := by
  let w := IFun.snd z X Word
  exact (((a.app2.up Word).mark ((e.up Word).zip w)).and
    (w.readsWord (b.up Word))).ex

theorem works_internal (z : ZFModel M) {R : Z} (r : R ∈ M) :
    IPred z (Works (M:=M) R) := by
  let c := IFun.fst z (Piece M) (IC M)
  let x := IFun.snd z (Piece M) (IC M)
  let y := IFun.snd z (Piece M × IC M) (IC M)
  let n := IFun.snd z ((Piece M × IC M) × IC M) ℕ
  have h := (((y.up ℕ).atReal n).iff
    (((c.up (IC M)).up ℕ).yes ((x.up (IC M)).up ℕ) n)).all
  exact ((c.omitted x).not.imp (((x.up (IC M)).relates y r).and h).ex).all

def failsAt (s : List ℕ → ℕ) (b p : ℕ → ℕ) (w : Word) : Prop :=
  ∃ n, width p n ≤ w.length ∧ ¬testPrefix (firstGame s) b p n (pad w)

def bitAtWord (s : List ℕ → ℕ) (p : ℕ → ℕ) (i : ℕ × Word) : Prop :=
  width p i.1 ≤ i.2.length ∧
    secondTape (firstGame s) (decodedBans p (pad i.2)) i.1 = true

theorem plot_piece_codes (z : ZFModel M) {s : List ℕ → ℕ} (h : strategyCode s ∈ M)
    {b p : ℕ → ℕ} (hb : playIn M b) (hp : playIn M p) :
    IPred z (failsAt s b p) ∧ IPred z (bitAtWord s p) := by
  obtain ⟨f,a,e⟩ := IFun.padding z
  have S := IFun.strat z h
  constructor
  · let w := IFun.fst z Word ℕ
    let n := IFun.snd z Word ℕ
    let P := IFun.const z (Word × ℕ) (⟨p,hp⟩ : IP M)
    refine (((P.widthOf n).le w.wlen).and (S.verifies hb P (a.comp w) n).not).ex.congr ?_
    intro d
    change (∃ i, width p i ≤ d.length ∧ ¬testPrefix (firstGame s) b p i (f d).val) ↔ _
    rw [e]; exact Iff.rfl
  · let n := IFun.fst z ℕ Word
    let w := IFun.snd z ℕ Word
    let P := IFun.const z (ℕ × Word) (⟨p,hp⟩ : IP M)
    refine (((P.widthOf n).le w.wlen).and (S.plotY P (a.comp w) n)).congr ?_
    rintro ⟨i,d⟩
    change (width p i ≤ d.length ∧
      secondTape (firstGame s) (decodedBans p (f d).val) i = true) ↔ _
    rw [e]; exact Iff.rfl

theorem pad_agrees {x : Tape} {v : Word} (h : x ∈ rawCylinder v) {n : ℕ}
    (l : n ≤ v.length) : ∀ i < n, x i = pad v i := by
  intro i r
  rw [rawCylinder_eq] at h
  have a : x i = v[i]'(r.trans_le l) := Set.mem_iInter.mp h ⟨i,r.trans_le l⟩
  simpa [pad,r.trans_le l] using a

theorem fails_open (s : List ℕ → ℕ) (b p : ℕ → ℕ) :
    (basicOpen (failsAt s b p))ᶜ = plot (firstGame s) (scale b) p := by
  ext x
  rw [Set.mem_compl_iff,plot,Set.mem_iInter]
  constructor
  · intro h n
    apply (finite_approx _ _ _ _ _).mp
    by_contra bad
    let v := tapePrefix x (width p n)
    have hx : x ∈ rawCylinder v := prefix_self_in_rawCylinder _ _
    have l : width p n ≤ v.length := by simp [v]
    exact h ⟨v,⟨n,l,mt (finite_local _ _ _ _ _ _ (pad_agrees hx l)).mpr bad⟩,hx⟩
  · rintro h ⟨v,⟨n,l,bad⟩,hv⟩
    exact bad ((finite_local _ _ _ _ _ _ (pad_agrees hv l)).mp
      ((finite_approx _ _ _ _ _).mpr (h n)))

theorem same_reads {p : ℕ → ℕ} {x y : Tape} {n : ℕ}
    (e : ∀ i < width p n, x i = y i) (s : SelectionMeasureI) :
    secondTape s (decodedBans p x) n = secondTape s (decodedBans p y) n := by
  apply congrArg Prod.snd
  apply congrArg (s n)
  funext j
  have le : (getTable (p j)).1 ≤ width p n :=
    le_max_of_le_right (Finset.le_sup (f:=fun i => (getTable (p i)).1)
      (Finset.mem_range.mpr j.isLt))
  exact congrArg (fun t => readBan ((getTable (p j)).2 t))
    (show (fun i : Fin (getTable (p j)).1 => x i) = (fun i : Fin (getTable (p j)).1 => y i)
      from funext fun i => e i (i.isLt.trans_le le))

theorem yes_open (s : List ℕ → ℕ) (p : ℕ → ℕ) (x : Tape) (i : ℕ) :
    secondTape (firstGame s) (decodedBans p x) i = true ↔
      x ∈ basicOpen (fun w => bitAtWord s p (i,w)) := by
  constructor
  · intro h
    let v := tapePrefix x (width p i)
    have hx : x ∈ rawCylinder v := prefix_self_in_rawCylinder _ _
    have l : width p i ≤ v.length := by simp [v]
    exact ⟨v,⟨l,(same_reads (pad_agrees hx l) _).symm.trans h⟩,hx⟩
  · rintro ⟨v,⟨l,h⟩,hx⟩
    exact (same_reads (pad_agrees hx l) _).trans h

theorem internal_piece (z : ZFModel M) {R : Z} {A : Basis} {b : ℕ → ℕ}
    {s : List ℕ → ℕ} (h : strategyCode s ∈ M) (hb : playIn M b)
    (w : IWins M R A b s) :
    ∃ c : Piece M, Works R c ∧ fairHaar (onSet c) ≠ 0 ∧
      ∀ x, realIn M x → x ∈ onSet c → x ∉ basicOpen A := by
  obtain ⟨p,hp,_,mass⟩ := positive_code z hb h w
  obtain ⟨u,v⟩ := plot_piece_codes z h hb hp
  let c : Piece M := (⟨_,u.mem⟩,⟨_,v.mem⟩)
  have dom : onSet c = plot (firstGame s) (scale b) p := fails_open s b p
  refine ⟨c,?_,dom.symm ▸ mass,?_⟩
  · intro x hx
    rw [dom] at hx
    obtain ⟨_,r,m⟩ := plot_valid z h w hp x.property hx
    exact ⟨⟨_,m⟩,r,yes_open _ _ _⟩
  · intro x hx e
    rw [dom] at e
    exact (plot_valid z h w hp hx e).1

end IU821Internal

