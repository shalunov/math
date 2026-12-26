import L821Streams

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

/-! A natural at an even move supplies two bits. At each odd move the
player bans the union of the cylinders in readBan. An over-budget move
loses for II. All decoders are total. -/
def bitsOf (a : ℕ) : Bool × Bool := (a.unpair.1 == 1,a.unpair.2 == 1)
def bitsCode (p : Bool × Bool) := Nat.pair p.1.toNat p.2.toNat

theorem bits_restore (p : Bool × Bool) : bitsOf (bitsCode p) = p := by
  rcases p with ⟨a,b⟩
  simp only [bitsOf,bitsCode,Nat.unpair_pair]
  cases a <;> cases b <;> rfl

def evenX (p : ℕ → ℕ) : Tape := fun i => (bitsOf (p (2*i))).1
def evenY (p : ℕ → ℕ) : Tape := fun i => (bitsOf (p (2*i))).2
def oddB (p : ℕ → ℕ) : ℕ → ClopenCode := fun i => readBan (p (2*i+1))

def Solovay (R : Z) (A : Basis) (b : ℕ → ℕ) (p : ℕ → ℕ) : Prop :=
  measureLegalBans (scale b) (oddB p) →
    evenX p ∉ basicOpen A ∧ holds R (evenX p) (evenY p) ∧
      ∀ i, evenX p ∉ (oddB p i).carrier

theorem internal_even (z : ZFModel M) :
    (∃ x : IP M → IC M, IFun z x ∧ ∀ p, (x p).val = evenX p.val) ∧
    (∃ y : IP M → IC M, IFun z y ∧ ∀ p, (y p).val = evenY p.val) := by
  let i := IFun.snd z (IP M) ℕ
  have e := ((IFun.fst z (IP M) ℕ).atPlay ((IFun.const z _ (2:ℕ)).mul i)).split
  constructor
  · apply IPred.stream
    exact (e.app1.equal (IFun.const z _ (1:ℕ))).congr fun _ => beq_iff_eq.symm
  · apply IPred.stream
    exact (e.app2.equal (IFun.const z _ (1:ℕ))).congr fun _ => beq_iff_eq.symm

theorem internal_payoff (z : ZFModel M) {R : Z} (r : R ∈ M) {A : Basis}
    (a : pool M A ∈ M) {b : ℕ → ℕ} (hb : playIn M b) :
    IPred z (fun p : IP M => Solovay R A b p.val) := by
  obtain ⟨⟨x,cx,ex⟩,⟨y,cy,ey⟩⟩ := internal_even z
  let i := IFun.snd z (IP M) ℕ
  let p := IFun.fst z (IP M) ℕ
  have j := ((IFun.const z _ (2:ℕ)).mul i).add (IFun.const z _ (1:ℕ))
  have d := p.atPlay j
  have k := (IFun.const z (IP M × ℕ) (⟨b,hb⟩ : IP M)).atPlay i
  have legal := (d.legalMeasure k).all
  have good := ((IFun.openConstant a cx).not.and
    ((cx.relates cy r).and (d.hits (cx.up ℕ)).not.all))
  refine (legal.imp good).congr fun u => ?_
  change (measureLegalBans (scale b) (oddB u.val) →
    (x u).val ∉ basicOpen A ∧ holds R (x u).val (y u).val ∧
      ∀ n, (x u).val ∉ (oddB u.val n).carrier) ↔ _
  rw [ex,ey]; exact Iff.rfl

/-- This is a scoped formula of the public language, with an internal
parameter obtained by Separation. Its specification is pointwise on all
internal plays, independently of any determination hypothesis. -/
theorem solovay_formula (z : ZFModel M) {R : Z} (r : R ∈ M) {A : Basis}
    (a : pool M A ∈ M) {b : ℕ → ℕ} (hb : playIn M b) :
    ∃ W ∈ M, W ⊆ plays M ∧ ∃ φ : Formula, φ.Scoped 2 ∧
      ∀ p, playIn M p → (φ.Realize M [playCode p,W] ↔ Solovay R A b p) := by
  let P := fun p : IP M => Solovay R A b p.val
  let W := pool M P
  have hm : W ∈ M := (internal_payoff z r a hb).mem
  have q : (root M [W]).more.Expresses (fun i => i.1.val ∈ W) :=
    (here _).mem (param (v:=[W]) hm 0 (by simp) rfl).lift
  obtain ⟨φ,hφ,f⟩ := q
  refine ⟨W,hm,?_,φ,hφ,fun p hp => ?_⟩
  · intro t ht
    obtain ⟨⟨x,_⟩,rfl⟩ := mem_range.mp ht
    exact playCode_mem x.property
  · exact (f (⟨playCode p,hp⟩,⟨()⟩)).trans (in_pool (x:=(⟨p,hp⟩ : IP M)))

theorem solovay_determined (z : ZFModel M) (ad : AD M) {R : Z} (r : R ∈ M)
    {A : Basis} (a : pool M A ∈ M) {b : ℕ → ℕ} (hb : playIn M b) :
    Determined M (Solovay R A b) := (internal_payoff z r a hb).det ad

end IU821Internal

