import IU13BMountTriangle
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}

inductive Shape where
  | negative
  | joint
  | unary (i : Fin 3)
  | binary (i j : Fin 3)

def Shape.test (p : Shape) (M : ZFCModel.{0}) (S U : M.obj) (x : Row M) : Prop :=
  match p with
  | .negative => ¬ Hit M S x
  | .joint => Hit M S x ∧ Hit M U x
  | .unary i => M.mem (x i) S
  | .binary i j => M.atPair S (x i) (x j)

def Shape.inside (p : Shape) (M : ZFCModel.{0}) (X S U : M.obj) (x : Row M) : Prop :=
  match p with
  | .negative => ¬ ThreeAt M X S x
  | .joint => ThreeAt M X S x ∧ ThreeAt M X U x
  | .unary i => M.mem (x i) S
  | .binary i j => graphIn M X S (x i) (x j)

theorem Shape.absolute (p : Shape) {x : Row M} (h : FiniteCore M X)
    (sx : M.mem S X) (ux : M.mem U X) (w : Within M X x) :
    p.inside M X S U x ↔ p.test M S U x := by
  cases p with
  | negative => exact not_congr (three_iff h sx w)
  | joint => exact and_congr (three_iff h sx w) (three_iff h ux w)
  | unary _ => exact Iff.rfl
  | binary i j => exact graphIn_iff h.trans sx (w i) (w j)

theorem Shape.adm (p : Shape) (M : ZFCModel.{0}) (a b : Nat) (ha : 3 < a) (hb : 3 < b) :
    Adm M (fun X s => p.inside M X (s a) (s b) (slots M s)) := by
  cases p with
  | negative => exact (three_adm M a ha).neg
  | joint => exact (three_adm M a ha).and (three_adm M b hb)
  | unary i => fin_cases i <;> first | exact member M 0 a | exact member M 1 a | exact member M 2 a
  | binary i j =>
    have e (s : Nat → M.obj) (k : Fin 3) : slots M s k = s k.val := by
      fin_cases k <;> rfl
    refine (graphIn_adm_wide M (a+4) a i.val j.val (by omega) (by omega) (by omega)).congr ?_
    intro X s
    simp only [Shape.inside,e]

def Displays (M : ZFCModel.{0}) (p : Shape) (X κ A S U : M.obj) :=
  ThreeAll M X κ (fun x => ThreeAt M X A x ↔ p.inside M X S U x)

theorem displays_iff {p : Shape} (h : FiniteCore M X) (kx : M.mem κ X)
    (ax : M.mem A X) (sx : M.mem S X) (ux : M.mem U X) :
    Displays M p X κ A S U ↔ ∀ x, Within M κ x → (Hit M A x ↔ p.test M S U x) := by
  unfold Displays
  rw [three_all h.trans kx]
  refine forall_congr' fun x => imp_congr_right fun a => ?_
  have b : Within M X x := fun i => h.trans _ kx _ (a i)
  exact iff_congr (three_iff h ax b) (p.absolute h sx ux b)
end IU13B1.Neeman
