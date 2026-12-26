import L821Count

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

theorem list_incl (u v : List ℕ) : listCode u ⊆ listCode v ↔ u.IsPrefix v := by
  rw [List.prefix_iff_getElem]
  constructor
  · intro h
    have q (i : ℕ) (l : i < u.length) : ∃ r : i < v.length, v[i] = u[i] :=
      digit_mem.mp (h (digit_mem.mpr ⟨l,rfl⟩))
    have l : u.length ≤ v.length := by
      by_contra! a
      exact (lt_irrefl _) (q _ a).choose
    exact ⟨l,fun i r => (q i r).choose_spec.symm⟩
  · rintro ⟨l,h⟩ e m
    obtain ⟨i,rfl⟩ := mem_range.mp m
    exact digit_mem.mpr ⟨i.isLt.trans_le l,(h i i.isLt).symm⟩

theorem word_incl (u v : Word) : wordCode u ⊆ wordCode v ↔ u.IsPrefix v := by
  rw [wordCode,wordCode,list_incl,List.prefix_iff_getElem,List.prefix_iff_getElem]
  simp only [List.length_map,List.getElem_map]
  have e : Function.Injective Bool.toNat := by intro x y; cases x <;> cases y <;> simp
  simp only [e.eq_iff]

theorem IFun.prefixOf {u v : X → Word} (a : IFun z u) (b : IFun z v) :
    IPred z (fun x => (u x).IsPrefix (v x)) :=
  (a.included b).congr fun _ => word_incl _ _

theorem IFun.stageCount {B : X → Basis} (h : IPred z (fun p : X × Word => B p.1 p.2))
    {n : X → ℕ} (a : IFun z n) :
    IFun z (fun x => (wordsAt (B x) (n x)).card) := by
  classical
  let S (x : X) := (wordsAt (B x) (n x)).image List.ofFn
  let w := IFun.snd z X Word
  let t := IFun.snd z (X × Word) Word
  let x := IFun.fst z X Word
  have p := ((h.pull ((x.up Word).zip t)).and (t.prefixOf (w.up Word))).ex
  have r : IPred z (fun u : X × Word => u.2 ∈ S u.1) := by
    refine ((w.wlen.equal (a.up Word)).and p).congr ?_
    rintro ⟨i,v⟩
    change v.length = n i ∧ (∃ w, B i w ∧ w.IsPrefix v) ↔ v ∈ S i
    rw [show S i = _ from rfl,Finset.mem_image]
    constructor
    · rintro ⟨e,k⟩
      rw [← e]
      exact ⟨v.get,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using k⟩,List.ofFn_get _⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨List.length_ofFn,(Finset.mem_filter.mp ht).2⟩
  exact (IPred.count (S:=S) r).congr fun _ => Finset.card_image_of_injective _ List.ofFn_injective

theorem IFun.banSize {f : X → ℕ} (a : IFun z f) :
    IFun z (fun x => banWidth (readBan (f x))) := by
  let x := IFun.fst z X ℕ
  let i := IFun.snd z X ℕ
  let w := IFun.snd z (X × ℕ) Word
  have p := ((((a.comp x).up Word).inBan w).and (w.wlen.equal (i.up Word))).ex
  apply IFun.maxOf p
  intro t k
  change banWidth (readBan (f t)) ≤ k ↔ ∀ i, (∃ w ∈ readBan (f t), w.length = i) → i ≤ k
  rw [banWidth,Finset.sup_le_iff]
  exact ⟨fun h i ⟨w,m,e⟩ => e ▸ h w m,fun h w m => h _ ⟨w,m,rfl⟩⟩

theorem IFun.banOK {f n : X → ℕ} (a : IFun z f) (b : IFun z n) :
    IPred z (fun x => banLegal (readBan (f x)) (n x)) := by
  have p := IFun.stageCount (B:=fun x w => w ∈ readBan (f x))
    ((a.up Word).inBan (IFun.snd z X Word)) a.banSize
  exact (p.mul b.pow2).le a.banSize.pow2

theorem IFun.legalMeasure {f n : X → ℕ} (a : IFun z f) (b : IFun z n) :
    IPred z (fun x => fairHaar (readBan (f x)).carrier ≤ (2⁻¹ : ℝ≥0∞)^(n x)) :=
  (a.banOK b).congr fun _ => ban_legal_iff _ _

end IU821Internal

