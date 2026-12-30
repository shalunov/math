import IU13BMountCodeCombine
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace HullCode
variable {f h b c d t' v' w' I' : M.obj}

namespace Book
variable (w : Book M P B A K I) (g : Rules M B A K)
include w

def Outputs (M : ZFCModel.{0}) (I U : M.obj) :=
  ∀ y, M.mem y U ↔ ∃ c, M.atPair I c y

def Stable (M : ZFCModel.{0}) (K U : M.obj) :=
  ∀ b t y, M.atPair K (M.ordered b t) y →
    (∀ i v, M.atPair t i v → M.mem v U) → M.mem y U

theorem outputs (h : Local M P) (ap : M.mem A P) :
    ∃ U, M.mem U P ∧ Outputs M I U := by
  have a : Adm M (fun X s => ∃ c, M.mem c X ∧ graphIn M X (s 2) c (s 4)) :=
    (graphIn_adm M 2 0 4 (by decide) (by decide) (by decide)).some 0
  obtain ⟨U,up,u⟩ := h.sep ap w.inside (fun X z t => ∃ c, M.mem c X ∧ graphIn M X z c t) a
  refine ⟨U,up,?_⟩
  intro y
  rw [u]
  constructor
  · rintro ⟨ya,c,cp,p⟩
    exact ⟨c,(graphIn_iff h.trans w.inside cp (h.trans _ ap _ ya)).mp p⟩
  rintro ⟨c,p⟩
  have cp := arg_left h.trans w.inside p
  exact ⟨(w.typed _ _ p).2,c,cp,(graphIn_iff h.trans w.inside cp (edge_mem h.trans w.inside p)).mpr p⟩

include g

theorem produces (h : Local M P) (bp : M.mem B P) (ap : M.mem A P)
    (core : FiniteCore M B) (lists : HasLists M B B) (out : Outputs M I U) :
    Stable M K U := by
  intro b t y op prev
  obtain ⟨bb,_,n,a,m⟩ := g.shape _ _ _ op
  obtain ⟨R,r⟩ := M.relate n B (push I (M.env t))
    (fun s => ∃ v, M.atPair (s 2) (s 1) v ∧ M.atPair (s 3) (s 0) v) (by sets16410)
  change M.Rel n B R (fun i c => ∃ v, M.atPair I c v ∧ M.atPair t i v) at r
  obtain ⟨q,k,z⟩ := select r (by
    intro i j
    obtain ⟨c,e⟩ := (out _).mp (prev _ _ (m.2 _ j).2)
    exact ⟨_,(w.typed _ _ e).1,_,e,(m.2 _ j).2⟩)
  have qb : M.mem q B := by
    rcases a with v|rfl
    · exact core.words (fun _ u => u) v k
    exact lists _ k
  apply (out y).mpr
  refine ⟨_,w.adjoin g h.toFiniteCore bp ap (core.ordered bb qb) op ⟨?_,?_⟩⟩
  · intro i d e
    obtain ⟨v,x,u⟩ := z i (pair_domain k e).1
    exact ⟨v,(map_at k e) ▸ x,u⟩
  intro i v e
  have j := (pair_domain m e).1
  obtain ⟨l,x,u⟩ := z i j
  exact ⟨_,(k.2 _ j).2,((map_at m u).symm.trans (map_at m e)) ▸ x⟩
end Book
end HullCode
end IU13B1.Neeman
