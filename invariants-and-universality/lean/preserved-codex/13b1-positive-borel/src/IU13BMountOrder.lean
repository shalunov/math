import IU13BMountCube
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

def EveryPair (M : ZFCModel.{0}) (X κ : M.obj) (p : M.obj → M.obj → Prop) :=
  ∀ i, M.mem i X → M.mem i κ → ∀ j, M.mem j X → M.mem j κ → p i j

def OrderAt (M : ZFCModel.{0}) (X κ S : M.obj) :=
  EveryPair M X κ (fun i j => graphIn M X S i j ↔ M.mem i j)

def SwapAt (M : ZFCModel.{0}) (X κ S T : M.obj) :=
  EveryPair M X κ (fun i j => graphIn M X T i j ↔ graphIn M X S j i)

def ProjectAt (M : ZFCModel.{0}) (X κ S U : M.obj) :=
  EveryPair M X κ (fun i j => graphIn M X S i j ↔
    ∃ k, M.mem k X ∧ M.mem k i ∧ ThreeAt M X U (Neeman.triple M i j k))

theorem pairs_iff {p q : M.obj → M.obj → Prop}
    (tx : M.isTrans X) (kx : M.mem κ X)
    (r : ∀ i j, M.mem i X → M.mem j X → (p i j ↔ q i j)) :
    EveryPair M X κ p ↔ ∀ i j, M.mem i κ → M.mem j κ → q i j :=
  ⟨fun a i j x y => (r i j (tx _ kx _ x) (tx _ kx _ y)).mp
    (a i (tx _ kx _ x) x j (tx _ kx _ y) y),
   fun a i ix x j jx y => (r i j ix jx).mpr (a i j x y)⟩

theorem order_iff (tx : M.isTrans X) (kx : M.mem κ X) (sx : M.mem S X) :
    OrderAt M X κ S ↔ ∀ i j, M.mem i κ → M.mem j κ → (M.atPair S i j ↔ M.mem i j) :=
  pairs_iff tx kx (fun _ _ a b => iff_congr (graphIn_iff tx sx a b) Iff.rfl)

theorem swap_iff (tx : M.isTrans X) (kx : M.mem κ X) (sx : M.mem S X) (ux : M.mem U X) :
    SwapAt M X κ S U ↔ ∀ i j, M.mem i κ → M.mem j κ → (M.atPair U i j ↔ M.atPair S j i) :=
  pairs_iff tx kx (fun _ _ a b => iff_congr (graphIn_iff tx ux a b) (graphIn_iff tx sx b a))

theorem project_iff (h : FiniteCore M X) (kx : M.mem κ X) (sx : M.mem S X) (ux : M.mem U X) :
    ProjectAt M X κ S U ↔ BPr M κ S U := by
  unfold ProjectAt BPr
  refine pairs_iff h.trans kx fun i j a b => iff_congr (graphIn_iff h.trans sx a b) ?_
  constructor
  · rintro ⟨k,c,d,t⟩
    exact ⟨k,d,(three_iff h ux (triple_in a b c)).mp t⟩
  rintro ⟨k,d,t⟩
  have c := h.trans _ a _ d
  exact ⟨k,c,d,(three_iff h ux (triple_in a b c)).mpr t⟩
end IU13B1.Neeman
