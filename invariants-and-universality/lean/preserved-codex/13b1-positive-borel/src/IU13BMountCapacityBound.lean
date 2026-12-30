import IU13BMountCapacityLayers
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

def Left (M : ZFCModel.{0}) : Test M := fun P G i y =>
  ∃ d, M.mem d P ∧ graphIn M P G i d ∧ ∃ f, M.mem f P ∧ OrderedIn M P d y f

theorem left_adm (M : ZFCModel.{0}) : AdmittedTest M (Left M) := by
  have u := graphIn_adm M 2 4 0 (by decide) (by decide) (by decide)
  exact (u.and ((ordered_test M 0 5 1 (by decide) (by decide) (by decide)).some 1)).some 0

theorem Layers.bound (l : Layers M P ρ α H G) (p : Local M P) (o : M.Ordinal ρ)
    (rp : M.mem ρ P) (v : Limit M P ρ) (ar : M.mem α ρ) :
    ∃ b, M.mem b ρ ∧ M.sub α b ∧ ∀ i, M.mem i α →
      ∀ a f, M.app G i = M.ordered a f → M.sub a b := by
  obtain ⟨W,w⟩ := l.graph
  have ap := p.trans _ rp _ ar
  obtain ⟨s,sp,m,t⟩ := p.choice _ (left_adm M) _ ap _ rp _ l.inside (by
    intro i ia
    obtain ⟨b,f,br,fp,e,_⟩ := l.code _ ia
    have d := (w.2 _ ia).2
    have dp := edge_mem p.trans l.inside d
    exact ⟨_,br,_,dp,(graphIn_iff p.trans l.inside (p.trans _ ap _ ia) dp).mpr d,_,fp,
      (ordered_in_iff p.trans dp (p.trans _ rp _ br) fp).mpr e⟩)
  obtain ⟨a,bad⟩ := not_forall.mp (v.regular _ ar _ sp m)
  obtain ⟨ra,no⟩ := Classical.not_imp.mp bad
  have room : ∃ b, M.mem b ρ ∧ M.sub α b ∧ M.sub a b := by
    rcases o.2.2 _ _ ra ar with rfl|lt|lt
    · exact ⟨_,ra,fun _ k => k,fun _ k => k⟩
    · exact ⟨_,ar,fun _ k => k,(ord_mem o ar).1 _ lt⟩
    exact ⟨_,ra,(ord_mem o ra).1 _ lt,fun _ k => k⟩
  obtain ⟨b,br,u,d⟩ := room
  refine ⟨b,br,u,?_⟩
  intro i ia y f g
  obtain ⟨x,xp,q,_,fp,e⟩ := t _ ia
  have h := map_at w ((graphIn_iff p.trans l.inside (p.trans _ ap _ ia) xp).mp q)
  have z := (ordered_in_iff p.trans xp (p.trans _ rp _ (m.2 _ ia).1) fp).mp e
  have eq := (ordered_inj (M := M) (g.symm.trans (h.trans z))).1
  rw [eq]
  rcases o.2.2 _ _ ra (m.2 _ ia).1 with l|l|l
  · exact (no ⟨_,ia,.inl l⟩).elim
  · exact (no ⟨_,ia,.inr l⟩).elim
  exact fun _ k => d _ ((ord_mem o ra).1 _ l _ k)
end Capacity
end IU13B1.Neeman
