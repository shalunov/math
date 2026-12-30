import IU13BMountCylinders
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}

def ThreeAt (M : ZFCModel.{0}) (X S : M.obj) (x : Row M) :=
  ∃ p, M.mem p X ∧ OrderedIn M X p (x 0) (x 1) ∧ graphIn M X S p (x 2)

theorem three_iff {S : M.obj} {x : Row M} (h : FiniteCore M X)
    (sx : M.mem S X) (w : Within M X x) : ThreeAt M X S x ↔ Hit M S x := by
  constructor
  · rintro ⟨p,a,d,f⟩
    obtain rfl := (ordered_in_iff h.trans a (w 0) (w 1)).mp d
    exact (graphIn_iff h.trans sx a (w 2)).mp f
  have a := h.ordered (w 0) (w 1)
  exact fun f => ⟨_,a,(ordered_in_iff h.trans a (w 0) (w 1)).mpr rfl,
    (graphIn_iff h.trans sx a (w 2)).mpr f⟩

def ThreeAll (M : ZFCModel.{0}) (X κ : M.obj) (p : Row M → Prop) :=
  ∀ a, M.mem a X → M.mem a κ → ∀ b, M.mem b X → M.mem b κ →
    ∀ d, M.mem d X → M.mem d κ → p (Neeman.triple M a b d)

theorem three_all {p : Row M → Prop} (t : M.isTrans X) (kx : M.mem κ X) :
    ThreeAll M X κ p ↔ ∀ v, Within M κ v → p v := by
  constructor
  · intro q v h
    have e : Neeman.triple M (v 0) (v 1) (v 2) = v := by
      funext i
      fin_cases i <;> rfl
    exact e ▸ q _ (t _ kx _ (h 0)) (h 0) _ (t _ kx _ (h 1)) (h 1) _ (t _ kx _ (h 2)) (h 2)
  exact fun q _ _ a _ _ b _ _ d => q _ (triple_in a b d)

def slots (M : ZFCModel.{0}) (s : Nat → M.obj) := Neeman.triple M (s 0) (s 1) (s 2)

theorem three_adm (M : ZFCModel.{0}) (a : Nat) (ha : 3 < a) :
    Adm M (fun X s => ThreeAt M X (s a) (slots M s)) := by
  have p := ordered_test M 3 0 1 (by decide) (by decide) (by decide)
  have r := graphIn_adm_wide M (a+4) a 3 2 (by omega) (by omega) (by omega)
  refine ((p.and r).some 3).congr ?_
  intro X s
  simp (disch := omega) only [ThreeAt,Function.update_self,Function.update_of_ne]
  rfl
end IU13B1.Neeman
