import IU13BMountCommuting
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

def VoidAt (M : ZFCModel.{0}) (X κ S : M.obj) :=
  ThreeAll M X κ (fun x => ¬ ThreeAt M X S x)

theorem void_iff (h : FiniteCore M X) (kx : M.mem κ X) (sx : M.mem S X) :
    VoidAt M X κ S ↔ ∀ x, Within M κ x → ¬ Hit M S x := by
  unfold VoidAt
  rw [three_all h.trans kx]
  exact forall_congr' fun _ => imp_congr_right fun w =>
    not_congr (three_iff h sx (fun i => h.trans _ kx _ (w i)))

def PreserveVoid (M : ZFCModel.{0}) (X κ Λ H : M.obj) :=
  ∀ S, M.mem S X → ∀ T, M.mem T X → graphIn M X H S T → VoidAt M X κ S → VoidAt M X Λ T

theorem void_adm (M : ZFCModel.{0}) :
    Adm M (fun X v => PreserveVoid M X (v 4) (v 5) (v 6)) := by
  have r := graphIn_adm_wide M 12 6 7 8 (by decide) (by decide) (by decide)
  have test (i a : Nat) (ha : 3 < a) :=
    ((member M 0 i).imp (((member M 1 i).imp (((member M 2 i).imp
      (three_adm M a ha).neg).all 2)).all 1)).all 0
  exact ((r.imp ((test 4 7 (by decide)).imp (test 5 8 (by decide)))).all 8).all 7

theorem Cube.image (c : Cube M κ ρ E F H) (y : FiniteCore M Y)
    (e : Elementary M Y X σ) (tx : M.isTrans X)
    (ky : M.mem κ Y) (ry : M.mem ρ Y) (ey : M.mem E Y) (fy : M.mem F Y) (hy : M.mem H Y) :
    Cube M (M.app σ κ) (M.app σ ρ) (M.app σ E) (M.app σ F) (M.app σ H) := by
  have a : Commutes M .negative κ ρ H H := fun _ _ _ _ b _ => c.compl _ _ b
  have b : Commutes M .joint κ ρ H H := fun _ _ _ _ r s => c.inter _ _ _ _ r s
  have d (i) : Commutes M (.unary i) κ ρ H E := fun _ _ _ _ r _ => c.unary _ _ r i
  have g (i j) : Commutes M (.binary i j) κ ρ H F := fun _ _ _ _ r _ => c.binary _ _ r i j
  refine ⟨?_,fun _ _ r => a.image y e tx ky ry hy hy _ _ _ _ r r,
    b.image y e tx ky ry hy hy,fun _ _ r i => (d i).image y e tx ky ry hy ey _ _ _ _ r r,
    fun _ _ r i j => (g i j).image y e tx ky ry hy fy _ _ _ _ r r⟩
  let v := fun i : Nat => if i = 4 then κ else ρ
  have mem i (_ : i < 6) : M.mem (v i) Y := by unfold v;split <;> assumption
  have q : PreserveVoid M Y κ ρ H ↔ PreserveVoid M X (M.app σ κ) (M.app σ ρ) (M.app σ H) :=
    elementary_transfer_parameters e (void_adm M) 6 v hy mem
  have h := q.mp (fun _ sy _ cy r z => (void_iff y ry cy).mpr
    (c.empty _ _ ((graphIn_iff y.trans hy sy cy).mp r) ((void_iff y ky sy).mp z)))
  intro S C p z
  have hx := (e.1.2 _ hy).1
  have sx := arg_left tx hx p
  have cx := edge_mem tx hx p
  have x := y.up e tx
  exact (void_iff x (e.1.2 _ ry).1 cx).mp (h _ sx _ cx ((graphIn_iff tx hx sx cx).mpr p)
    ((void_iff x (e.1.2 _ ky).1 sx).mpr z))
end IU13B1.Neeman
