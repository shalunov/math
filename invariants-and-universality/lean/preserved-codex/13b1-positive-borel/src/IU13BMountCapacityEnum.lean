import IU13BMountCapacityInduction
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

namespace Capacity
open Calculus
variable {b c f h k m v' a' s' t' i' j' : M.obj}

theorem reverse (p : Local M P) (ap : M.mem A P) (bp : M.mem B P)
    (fp : M.mem f P) (m : M.Map f A B) (j : M.InjOn f A) (za : M.mem z A) :
    ∃ g, M.mem g P ∧ M.Map g B A ∧ M.Onto g B A := by
  have a : AdmittedTest M (fun X f y x => ∀ v, M.mem v X → graphIn M X f v y → x = v) :=
    ((graphIn_adm M 2 3 4 (by decide) (by decide) (by decide)).imp (equal M 5 3)).all 3
  obtain ⟨g,gp,mg,t⟩ := p.choice _ a _ bp _ ap _ fp (by
    intro y yb
    have yp := p.trans _ bp _ yb
    by_cases u : ∃ x, M.atPair f x y
    · obtain ⟨x,q⟩ := u
      have xa := (pair_domain m q).1
      refine ⟨x,xa,?_⟩
      intro v vp w
      have e := (graphIn_iff p.trans fp vp yp).mp w
      exact j _ _ xa (pair_domain m e).1 ((map_at m q).trans (map_at m e).symm)
    exact ⟨z,za,fun _ vp w => (u ⟨_,(graphIn_iff p.trans fp vp yp).mp w⟩).elim⟩)
  refine ⟨g,gp,mg,?_⟩
  intro x xa
  have v := m.2 _ xa
  have xp := p.trans _ ap _ xa
  exact ⟨_,v.1,t _ v.1 _ xp ((graphIn_iff p.trans fp xp (p.trans _ bp _ v.1)).mpr v.2)⟩

theorem enumerate (p : Local M P) (l : Bounds M P) (v : Limit M P ρ)
    (h : History M P ρ H) (top : M.atPair H ρ D) (ne : M.mem z D)
    (wp : M.mem W P) (cart : M.Product ρ ρ W)
    (fp : M.mem f P) (m : M.Map f W ρ) (j : M.InjOn f W) :
    ∃ g, M.mem g P ∧ M.Map g ρ D ∧ M.Onto g ρ D := by
  have dp := edge_mem p.trans h.book top
  obtain ⟨G,t⟩ := layers p l v h.ord.1 h.height h top
    (fun _ ir _ ia => below p l v h ir ia)
  obtain ⟨g,gp,u,d⟩ := t.index p h.height h top wp (by
    intro i ir a k q y ya
    obtain ⟨_,_,br,_,r,_⟩ := t.code i ir
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (q.symm.trans r)
    exact (cart _).mpr ⟨_,_,ir,h.ord.1 _ br _ ya,rfl⟩)
  obtain ⟨s,sp,n,e⟩ := p.compose dp wp h.height gp fp u m
  exact reverse p dp h.height sp n (fun x y a b eq => d _ _ a b
    (j _ _ (u.2 _ a).1 (u.2 _ b).1 (((e _ a).symm.trans eq).trans (e _ b)))) ne
end Capacity
end IU13B1.Neeman
