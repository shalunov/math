import L821Legality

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

theorem IFun.graph_in {f : ℕ → Y} (p : IFun z f) :
    graph (fun i => tag M (f i)) ∈ M := by
  convert p.mem using 1
  refine ZFSet.ext fun u => ?_
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := mem_range.mp h
    exact (table_eq (x:=i) (f:=f)).mpr rfl
  · intro h
    obtain ⟨⟨⟨i,y⟩,r⟩,rfl⟩ := mem_range.mp h
    change f i = y at r
    subst y
    exact mem_range.mpr ⟨i,rfl⟩

theorem IFun.play {f : ℕ → ℕ} (p : IFun z f) : playIn M f := p.graph_in

theorem IPred.tape {f : Tape} (p : IPred z (fun i => f i = true)) : realIn M f := p.mem

theorem IFun.stream {f : X → ℕ → ℕ} (h : IFun z (fun p : X × ℕ => f p.1 p.2)) :
    ∃ p : X → IP M, IFun z p ∧ ∀ x, (p x).val = f x := by
  have v (x : X) : playIn M (f x) := (h.comp ((IFun.const z ℕ x).zip (IFun.id z ℕ))).play
  let x := IFun.fst z X (IP M)
  let y := IFun.snd z X (IP M)
  let i := IFun.snd z (X × IP M) ℕ
  have r := ((h.comp ((x.up ℕ).zip i)).equal ((y.up ℕ).atPlay i)).all
  refine ⟨fun t => ⟨_,v t⟩,IFun.unique z r ?_,fun _ => rfl⟩
  exact fun _ _ => ⟨fun e => Subtype.ext (funext e),by rintro rfl _; rfl⟩

theorem IPred.stream {f : X → Tape} (h : IPred z (fun p : X × ℕ => f p.1 p.2 = true)) :
    ∃ p : X → IC M, IFun z p ∧ ∀ x, (p x).val = f x := by
  have v (x : X) : realIn M (f x) := (h.fix x).tape
  let x := IFun.fst z X (IC M)
  let y := IFun.snd z X (IC M)
  let i := IFun.snd z (X × IC M) ℕ
  have r := ((h.pull ((x.up ℕ).zip i)).iff ((y.up ℕ).atReal i)).all
  refine ⟨fun t => ⟨_,v t⟩,IFun.unique z r ?_,fun _ => rfl⟩
  exact fun _ _ => ⟨fun e => Subtype.ext (funext fun j => Bool.eq_iff_iff.mpr (e j)),
    by rintro rfl _; exact Iff.rfl⟩

theorem IFun.atStream {f : X → ℕ → ℕ} (h : IFun z (fun p : X × ℕ => f p.1 p.2))
    {n : Y → ℕ} {x : Y → X} (a : IFun z x) (b : IFun z n) :
    IFun z (fun y => f (x y) (n y)) := h.comp (a.zip b)

theorem IPred.toBasis {B : ℕ → Basis}
    (h : IPred z (fun p : ℕ × Word => B p.1 p.2)) :
    opensCode B ∈ M := h.mem

theorem IPred.toOpen {B : ℕ → Basis}
    (h : IPred z (fun p : ℕ × Word => B p.1 p.2)) :
    openSequence M (fun i => basicOpen (B i)) := ⟨_,h.toBasis,fun _ => rfl⟩

theorem IFun.openSet {D : X → Marked M Word} {x : X → IC M}
    (h : IFun z D) (a : IFun z x) :
    IPred z (fun u => (x u).val ∈ basicOpen (D u).val) := by
  let w := IFun.snd z X Word
  exact (((h.up Word).mark w).and (w.readsWord (a.up Word))).ex

theorem IFun.openConstant {B : Basis} (h : pool M B ∈ M)
    {x : X → IC M} (a : IFun z x) :
    IPred z (fun u => (x u).val ∈ basicOpen B) :=
  (IFun.const z X (⟨B,h⟩ : Marked M Word)).openSet a

theorem IPred.det {P : (ℕ → ℕ) → Prop}
    (p : IPred z (fun x : IP M => P x.val)) (ad : AD M) : Determined M P := by
  let W := pool M (fun x : IP M => P x.val)
  apply ad.forFormula z [W] (by simp [W,p.mem]) (fun a => a ∈ W)
  · exact (here _).mem (param (v:=[W]) p.mem 0 (by simp) rfl).lift
  exact fun f hf => in_pool (x:=(⟨f,hf⟩ : IP M))

end IU821Internal

