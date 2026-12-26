import L821Merge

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

theorem internal_real_sequence (z : ZFModel M) (ad : AD M)
    {P : ℕ × IP M → Prop} (u : IPred z P) (e : ∀ n, ∃ p, P (n,p)) :
    ∃ f : ℕ → IP M, IFun z f ∧ ∀ n, P (n,f n) := by
  have a (n : ℕ) : ∃ p, playIn M p ∧ pair (nat n) (playCode p) ∈ pool M P := by
    obtain ⟨v,hv⟩ := e n
    exact ⟨v.val,v.property,(in_rel (M:=M) (x:=n) (y:=v)).mpr hv⟩
  obtain ⟨f,hf,h⟩ := ad.real_choice z u.mem a
  let g := fun n => (⟨f n,(h n).1⟩ : IP M)
  have r : IFun z g := by
    refine IFun.unique z ((IFun.id z (ℕ × IP M)).inSet hf) ?_
    intro n p
    exact (mem_graph (fun i => playCode (f i)) n (playCode p.val)).trans
      ⟨fun d => Subtype.ext (playCode_injective d),by rintro rfl; rfl⟩
  exact ⟨g,r,fun n => (in_rel (M:=M) (x:=n) (y:=g n)).mp (h n).2⟩

def sideA (p : IP M) (w : Word) :=
  ∃ i, readWord i = w ∧ p.val (Nat.pair 0 i) = 1
def sideB (p : IP M) (a : ℕ × Word) :=
  ∃ i, readWord i = a.2 ∧ p.val (Nat.pair 1 (Nat.pair a.1 i)) = 1

theorem decode_all (z : ZFModel M) :
    IPred z (fun t : IP M × Word => sideA t.1 t.2) ∧
    IPred z (fun t : IP M × (ℕ × Word) => sideB t.1 t.2) := by
  constructor
  · let x := IFun.fst z (IP M) Word
    let w := IFun.snd z (IP M) Word
    let i := IFun.snd z (IP M × Word) ℕ
    have k := (IFun.const z _ (0:ℕ)).npair i
    exact ((i.asWord.equal (w.up ℕ)).and
      (((x.up ℕ).atPlay k).equal (IFun.const z _ (1:ℕ)))).ex
  · let x := IFun.fst z (IP M) (ℕ × Word)
    let w := IFun.snd z (IP M) (ℕ × Word)
    let i := IFun.snd z (IP M × ℕ × Word) ℕ
    have k := (IFun.const z _ (1:ℕ)).npair ((w.app1.up ℕ).npair i)
    exact ((i.asWord.equal (w.app2.up ℕ)).and
      (((x.up ℕ).atPlay k).equal (IFun.const z _ (1:ℕ)))).ex

def decodePiece (z : ZFModel M) (p : IP M) : Piece M :=
  ((decode_all z).1.fiber p,(decode_all z).2.fiber p)

theorem decode_internal (z : ZFModel M) : IFun z (decodePiece z) :=
  (decode_all z).1.collect.zip (decode_all z).2.collect

def encTest (c : Piece M) (i : ℕ) : Prop :=
  (i.unpair.1 = 0 ∧ c.1.val (readWord i.unpair.2)) ∨
  (i.unpair.1 = 1 ∧ c.2.val (i.unpair.2.unpair.1,readWord i.unpair.2.unpair.2))

theorem enc_test (z : ZFModel M) (c : Piece M) : IPred z (encTest c) := by
  let i := (IFun.id z ℕ).split
  have a : IPred z c.1.val := ⟨c.1.property⟩
  have b : IPred z c.2.val := ⟨c.2.property⟩
  let j := i.app2.split
  exact ((i.app1.equal (IFun.const z ℕ (0:ℕ))).and (a.pull i.app2.asWord)).or
    ((i.app1.equal (IFun.const z ℕ (1:ℕ))).and (b.pull (j.app1.zip j.app2.asWord)))

theorem decode_surj (z : ZFModel M) : Function.Surjective (decodePiece z) := by
  classical
  intro c
  let p := fun i => (decide (encTest c i)).toNat
  have hp : playIn M p := (enc_test z c).asDigit.play
  let u : IP M := ⟨p,hp⟩
  have e (i) : u.val i = 1 ↔ encTest c i := by simp [u,p]
  refine ⟨u,Prod.ext (Subtype.ext (funext fun w => propext ?_))
    (Subtype.ext (funext fun a => propext ?_))⟩
  · change sideA u w ↔ c.1.val w
    simp only [sideA,e,encTest,Nat.unpair_pair]
    constructor
    · rintro ⟨i,rfl,h⟩
      simpa using h
    · exact fun h => ⟨storeWord w,word_roundtrip _,Or.inl ⟨trivial,by rwa [word_roundtrip]⟩⟩
  · change sideB u a ↔ c.2.val a
    simp only [sideB,e,encTest,Nat.unpair_pair]
    constructor
    · rintro ⟨i,d,h⟩
      simpa [d] using h
    · exact fun h => ⟨storeWord a.2,word_roundtrip _,Or.inr ⟨trivial,by rwa [word_roundtrip]⟩⟩

theorem piece_sequence (z : ZFModel M) (ad : AD M) {P : ℕ × Piece M → Prop}
    (h : IPred z P) (e : ∀ n, ∃ c, P (n,c)) :
    ∃ f : ℕ → Piece M, IFun z f ∧ ∀ n, P (n,f n) := by
  let x := IFun.fst z ℕ (IP M)
  let y := IFun.snd z ℕ (IP M)
  have v := h.pull (x.zip ((decode_internal z).comp y))
  have u (n : ℕ) : ∃ p, P (n,decodePiece z p) := by
    obtain ⟨c,hc⟩ := e n
    obtain ⟨p,rfl⟩ := decode_surj z c
    exact ⟨p,hc⟩
  obtain ⟨f,hf,r⟩ := internal_real_sequence z ad v u
  exact ⟨_,(decode_internal z).comp hf,r⟩

end IU821Internal

