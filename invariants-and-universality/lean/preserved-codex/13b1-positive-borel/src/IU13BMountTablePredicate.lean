import IU13BMountTableRoom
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
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace Calculus
open HullCode
variable {f b c d t' I' T' : M.obj}

abbrev Predicate (M : ZFCModel.{0}) := M.obj → M.obj → M.obj → M.obj → M.obj → Prop

def Expressible (M : ZFCModel.{0}) (R : Predicate M) :=
  Adm M (fun X u => R X (u 2) (u 0) (u 1) (u 3))

def Parse (M : ZFCModel.{0}) (R : Predicate M) (X p z : M.obj) :=
  ∃ k, M.mem k X ∧ ∃ y, M.mem y X ∧ OrderedIn M X z k y ∧
    ∃ b, M.mem b X ∧ ∃ s, M.mem s X ∧ OrderedIn M X k b s ∧ R X p b s y

theorem parse_adm {R : Predicate M} (r : Expressible M R) :
    Adm M (fun X v => Parse M R X (v 2) (v 4)) := by
  have u := ordered_test M 4 5 3 (by decide) (by decide) (by decide)
  have v := ordered_test M 5 0 1 (by decide) (by decide) (by decide)
  exact ((u.and (((v.and r).some 1).some 0)).some 3).some 5

structure Written (M : ZFCModel.{0}) (R : Predicate M) (P B A p K : M.obj) : Prop where
  inside : M.mem K P
  rule : Rules M B A K
  spec : ∀ b s y, M.atPair K (M.ordered b s) y ↔
    M.mem b P ∧ M.mem s P ∧ M.mem y P ∧ R P p b s y

theorem write {R : Predicate M} (r : Expressible M R)
    (h : Local M P) (l : Bounds M P) (bp : M.mem B P) (ap : M.mem A P) (pp : M.mem p P)
    (shape : ∀ b s y, M.mem b P → M.mem s P → M.mem y P → R P p b s y →
      M.mem b B ∧ M.mem y A ∧ ∃ n, Arity M n ∧ M.Map s n A)
    (unique : ∀ b s x y, M.mem b P → M.mem s P → M.mem x P → M.mem y P →
      R P p b s x → R P p b s y → x = y) :
    ∃ K, Written M R P B A p K := by
  obtain ⟨U,u,q⟩ := rows_box h l ap
  obtain ⟨V,v,z⟩ := pair_box h l bp u
  obtain ⟨W,w,a⟩ := pair_box h l v ap
  obtain ⟨K,k,t⟩ := h.sep w pp (Parse M R) (parse_adm r)
  have iff' b s y : M.atPair K (M.ordered b s) y ↔
      M.mem b P ∧ M.mem s P ∧ M.mem y P ∧ R P p b s y := by
    constructor
    · intro e
      obtain ⟨_,_,f,_,g,o,_,i,_,j,o',p'⟩ := (t _).mp e
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans (h.trans _ k _ e) f g).mp o)
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans f i j).mp o')
      exact ⟨i,j,g,p'⟩
    rintro ⟨i,j,m,e⟩
    obtain ⟨bb,ya,n,nw,d⟩ := shape _ _ _ i j m e
    have o := h.ordered i j
    exact (t _).mpr ⟨a _ _ (z _ _ bb (q _ _ nw j d)) ya,_,o,_,m,
      (ordered_in_iff h.trans (h.ordered o m) o m).mpr rfl,
      _,i,_,j,(ordered_in_iff h.trans o i j).mpr rfl,e⟩
  refine ⟨K,k,⟨?_,?_⟩,iff'⟩
  · intro b s y t'
    obtain ⟨i,j,m,g⟩ := (iff' _ _ _).mp t'
    exact shape _ _ _ i j m g
  intro b s x y p₁ p₂
  obtain ⟨i,j,m,g⟩ := (iff' _ _ _).mp p₁
  obtain ⟨_,_,n,d⟩ := (iff' _ _ _).mp p₂
  exact unique _ _ _ _ i j m n g d
end Calculus
end IU13B1.Neeman
