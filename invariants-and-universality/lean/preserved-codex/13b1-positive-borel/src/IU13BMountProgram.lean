import IU13BMountTransition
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

namespace HullCode
variable {f h b c d t' v' w' I' : M.obj}

def Arity (M : ZFCModel.{0}) (n : M.obj) := M.mem n M.omega ∨ n = M.omega

structure Rules (M : ZFCModel.{0}) (B A K : M.obj) : Prop where
  shape : ∀ b t y, M.atPair K (M.ordered b t) y →
    M.mem b B ∧ M.mem y A ∧ ∃ n, Arity M n ∧ M.Map t n A
  unique : ∀ b t x y, M.atPair K (M.ordered b t) x → M.atPair K (M.ordered b t) y → x = y

def Arguments (M : ZFCModel.{0}) (I q t : M.obj) :=
  (∀ i d, M.atPair q i d → ∃ v, M.atPair I d v ∧ M.atPair t i v) ∧
  ∀ i v, M.atPair t i v → ∃ d, M.atPair q i d ∧ M.atPair I d v

def Checked (M : ZFCModel.{0}) (B K I : M.obj) :=
  ∀ c y, M.atPair I c y → M.mem c B ∧
    ∃ b q t k, c = M.ordered b q ∧ k = M.ordered b t ∧ M.atPair K k y ∧ Arguments M I q t

theorem Arguments.compatible (g : Rules M B A K) (a : Arguments M I q s)
    (b' : Arguments M I' q t)
    (u : M.atPair K (M.ordered b s) x) (v : M.atPair K (M.ordered b t) y)
    (smaller : ∀ i d, M.atPair q i d → ∀ r w, M.atPair I d r → M.atPair I' d w → r = w) :
    x = y := by
  obtain ⟨_,_,_,_,m⟩ := g.shape _ _ _ u
  obtain ⟨_,_,_,_,n⟩ := g.shape _ _ _ v
  have e : s = t := by
    apply M.laws.ext
    intro z
    constructor
    · intro zs
      obtain ⟨i,hi,rfl⟩ := m.1 _ zs
      obtain ⟨d,p,w⟩ := a.2 _ _ (m.2 _ hi).2
      obtain ⟨l,h',k⟩ := b'.1 _ _ p
      rw [smaller _ _ p _ _ w h']
      exact k
    intro zt
    obtain ⟨i,hi,rfl⟩ := n.1 _ zt
    obtain ⟨d,p,w⟩ := b'.2 _ _ (n.2 _ hi).2
    obtain ⟨l,h',k⟩ := a.1 _ _ p
    rw [←smaller _ _ p _ _ h' w]
    exact k
  exact g.unique _ _ _ _ u (e.symm ▸ v)

theorem Checked.child (a : Checked M B K I) (u : M.atPair I c x)
    (a' : Checked M B K I') (v : M.atPair I' c y)
    (g : Rules M B A K) (ne : x ≠ y) :
    ∃ b q i d r w, c = M.ordered b q ∧ M.atPair q i d ∧ M.atPair I d r ∧ M.atPair I' d w ∧ r ≠ w := by
  obtain ⟨_,b,q,t,_,e,rfl,h,k⟩ := a _ _ u
  obtain ⟨_,b',q',t',_,e',rfl,h',k'⟩ := a' _ _ v
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (e.symm.trans e')
  by_contra no
  exact ne (k.compatible g k' h h' (fun i d p r w z z' =>
    Classical.byContradiction (fun n => no ⟨_,_,_,_,_,_,e,p,z,z',n⟩)))
end HullCode
end IU13B1.Neeman
