import L821Decode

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

abbrev Marked (M : Z) (X : Type) [GameData M X] := {P : X → Prop // pool M P ∈ M}

instance : GameData M (Marked M X) where
  code := fun p => pool M p.val
  inj := by
    intro p q e
    refine Subtype.ext (funext fun i => propext ?_)
    change pool M p.val = pool M q.val at e
    rw [← in_pool (M:=M) (P:=p.val),← in_pool (M:=M) (P:=q.val),e]
  resident := by
    intro z
    convert z.ipow_mem (space_mem z X) using 1
    apply ZFSet.ext
    intro u
    rw [mem_range,mem_ipow]
    constructor
    · rintro ⟨⟨P,p⟩,rfl⟩
      refine ⟨?_,p⟩
      intro y hy
      obtain ⟨⟨x,h⟩,rfl⟩ := mem_range.mp hy
      exact tag_in _ x
    · rintro ⟨sub,m⟩
      have eq : pool M (fun x : X => tag M x ∈ u) = u := by
        apply ZFSet.ext
        intro y
        constructor
        · intro h
          obtain ⟨⟨x,a⟩,rfl⟩ := mem_range.mp h
          exact a
        · intro h
          obtain ⟨x,rfl⟩ := mem_range.mp (sub h)
          exact in_pool.mpr h
      exact ⟨⟨_,eq.symm ▸ m⟩,eq⟩

theorem IFun.mark {f : X → Marked M Y} {g : X → Y} (a : IFun z f) (b : IFun z g) :
    IPred z (fun x => (f x).val (g x)) :=
  (b.memOf a).congr fun _ => in_pool

theorem IPred.fix {P : X × Y → Prop} (p : IPred z P) (x : X) :
    IPred z (fun y => P (x,y)) := p.pull ((IFun.const z Y x).zip (IFun.id z Y))

def IPred.fiber {P : X × Y → Prop} (p : IPred z P) (x : X) : Marked M Y :=
  ⟨_,(p.fix x).mem⟩

theorem IPred.collect {P : X × Y → Prop} (p : IPred z P) : IFun z p.fiber := by
  let x := IFun.fst z X (Marked M Y)
  let t := IFun.snd z X (Marked M Y)
  let y := IFun.snd z (X × Marked M Y) Y
  apply IFun.unique z ((p.pull ((x.up Y).zip y)).iff ((t.up Y).mark y)).all
  intro a b
  exact ⟨fun h => Subtype.ext (funext fun i => propext (h i)),by rintro rfl _; exact Iff.rfl⟩

theorem IPred.fin (z : ZFModel M) {P : X → Prop} (h : Set.Finite {x | P x}) :
    IPred z P := by
  have aux (s : Set X) (hs : s.Finite) : IPred z (fun x => x ∈ s) := by
    induction s,hs using Set.Finite.induction_on with
    | empty =>
      refine ((IFun.id z X).equal (IFun.id z X)).not.congr ?_
      intro a; simp
    | @insert a s _ _ ih =>
      exact (( (IFun.id z X).equal (IFun.const z X a)).or ih).congr fun _ => Iff.rfl
  exact aux _ h

def Numbered (M : Z) {Y : Type} [GameData M Y] (P : Y → Prop) (n : ℕ) : Prop :=
  ∃ r : Marked M (Y × ℕ), ∀ y, P y → ∃ i, i < n ∧ r.val (y,i) ∧
    ∀ t, r.val (t,i) → t = y

theorem numbered_iff (z : ZFModel M) (S : Finset Y) (n : ℕ) :
    Numbered M (fun y => y ∈ S) n ↔ S.card ≤ n := by
  classical
  constructor
  · rintro ⟨r,h⟩
    choose f hf using fun y : S => h y.val y.property
    let g := fun y : S => (⟨f y,(hf y).1⟩ : Fin n)
    have inj : Function.Injective g := by
      intro y t e
      have eq : f y = f t := congrArg Fin.val e
      exact Subtype.ext ((hf t).2.2 _ (eq ▸ (hf y).2.1))
    simpa using Fintype.card_le_of_injective g inj
  · intro l
    let g : S ↪ Fin n := (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb (by simpa using l))
    let T := Set.range (fun y : S => (y.val,(g y).val))
    have f : IPred z (fun p => p ∈ T) := IPred.fin z (Set.finite_range _)
    refine ⟨⟨_,f.mem⟩,fun y hy => ⟨_,(g ⟨y,hy⟩).isLt,⟨⟨y,hy⟩,rfl⟩,?_⟩⟩
    rintro t ⟨v,e⟩
    obtain ⟨a,b⟩ := Prod.mk.inj e
    exact a.symm.trans (congrArg Subtype.val (g.injective (Fin.ext b)))

theorem IPred.numbered {P : X × Y → Prop} (p : IPred z P) {f : X → ℕ} (a : IFun z f) :
    IPred z (fun x => Numbered M (fun y => P (x,y)) (f x)) := by
  let R := Marked M (Y × ℕ)
  let x := IFun.fst z X R
  let r := IFun.snd z X R
  let y := IFun.snd z (X × R) Y
  let i := IFun.snd z ((X × R) × Y) ℕ
  let t := IFun.snd z (((X × R) × Y) × ℕ) Y
  have unique := (((((r.up Y).up ℕ).up Y).mark (t.zip (i.up Y))).imp
    (t.equal ((y.up ℕ).up Y))).all
  have k := ((i.lt (((a.comp x).up Y).up ℕ)).and
    ((((r.up Y).up ℕ).mark ((y.up ℕ).zip i)).and unique)).ex
  exact ((p.pull ((x.up Y).zip y)).imp k).all.ex

theorem IPred.count {S : X → Finset Y} (p : IPred z (fun i : X × Y => i.2 ∈ S i.1)) :
    IFun z (fun x => (S x).card) := by
  let n := IFun.snd z X ℕ
  let x := IFun.fst z X ℕ
  let y := IFun.snd z (X × ℕ) Y
  have a : IPred z (fun d : X × ℕ => (S d.1).card ≤ d.2) :=
    ((p.pull ((x.up Y).zip y)).numbered n).congr fun t => numbered_iff z (S t.1) t.2
  let i := IFun.snd z (X × ℕ) ℕ
  apply IFun.unique z (a.and (((a.pull ((x.up ℕ).zip i)).imp ((n.up ℕ).le i)).all))
  intro t k
  change (S t).card ≤ k ∧ (∀ i, (S t).card ≤ i → k ≤ i) ↔ (S t).card = k
  exact ⟨fun h => le_antisymm h.1 (h.2 _ le_rfl),fun e => ⟨e.le,fun _ h => e.ge.trans h⟩⟩

theorem IFun.maxOf {P : X × ℕ → Prop} (p : IPred z P)
    {g : X → ℕ} (e : ∀ x k, g x ≤ k ↔ ∀ i, P (x,i) → i ≤ k) : IFun z g := by
  let n := IFun.snd z X ℕ
  let x := IFun.fst z X ℕ
  let i := IFun.snd z (X × ℕ) ℕ
  have a : IPred z (fun t : X × ℕ => g t.1 ≤ t.2) :=
    (((p.pull ((x.up ℕ).zip i)).imp (i.le (n.up ℕ))).all).congr fun t => (e t.1 t.2).symm
  apply IFun.unique z (a.and (((a.pull ((x.up ℕ).zip i)).imp ((n.up ℕ).le i)).all))
  intro t k
  change g t ≤ k ∧ (∀ i, g t ≤ i → k ≤ i) ↔ g t = k
  exact ⟨fun h => le_antisymm h.1 (h.2 _ le_rfl),fun q => ⟨q.le,fun _ h => q.ge.trans h⟩⟩

end IU821Internal

