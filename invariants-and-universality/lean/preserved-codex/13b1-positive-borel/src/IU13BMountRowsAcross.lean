import IU13BMountColumns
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
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}

namespace Columns
variable (c₁ : Columns M Q κ n C)
include c₁

theorem at_point (ik : M.mem i κ) (t : M.isTrans B) (cb : M.mem C B) :
    ∃ y, M.Map y n B ∧ ∀ j, M.mem j n → M.app y j = M.app (M.app C j) i := by
  obtain ⟨D,r⟩ := M.relate n B (push C (M.env i))
    (fun s => ∃ f, M.atPair (s 2) (s 0) f ∧ M.atPair f (s 3) (s 1)) (by sets16410)
  change M.Rel n B D (fun j x => ∃ f, M.atPair C j f ∧ M.atPair f i x) at r
  obtain ⟨y,m,h⟩ := select r (by
    intro j jn
    have q := (c₁.family.2 _ jn).2
    have u := ((c₁.functions _ jn).2 _ ik).2
    exact ⟨_,edge_mem t (edge_mem t cb q) u,_,q,u⟩)
  refine ⟨y,m,fun j jn => ?_⟩
  obtain ⟨_,a,b⟩ := h _ jn
  rw [←map_at c₁.family a] at b
  exact (map_at (c₁.functions _ jn) b).symm

theorem transpose (h : Local M Q) (b : Bounds M Q)
    (k : M.mem κ Q) (nw : M.mem n M.omega) :
    ∃ V, M.mem V Q ∧ M.Map V κ Q ∧
      ∀ i, M.mem i κ → M.Map (M.app V i) n Q ∧
        ∀ j, M.mem j n → M.app (M.app V i) j = M.app (M.app C j) i := by
  have cq := h.rows n nw C c₁.family
  obtain ⟨B,bq,cb,t⟩ := b _ cq
  obtain ⟨U,uq,u⟩ := h.all_codes nw bq
  have test : AdmittedTest M (fun X C i y => ∀ j, M.mem j X → ∀ f, M.mem f X →
      ∀ x, M.mem x X → graphIn M X C j f → graphIn M X f i x → graphIn M X y j x) :=
    (((((graphIn_adm M 2 0 1 (by decide) (by decide) (by decide)).imp
       ((graphIn_adm M 1 4 3 (by decide) (by decide) (by decide)).imp
       (graphIn_adm M 5 0 3 (by decide) (by decide) (by decide)))).all 3).all 1).all 0)
  obtain ⟨V,vq,m,l⟩ := h.choice _ test _ k _ uq _ cq (by
    intro i ik
    obtain ⟨y,my,f⟩ := c₁.at_point ik t cb
    have yu := (u _).mpr my
    refine ⟨y,yu,?_⟩
    intro j jq g gq x xq a d
    have w := (graphIn_iff h.trans cq jq gq).mp a
    have jn := (pair_domain c₁.family w).1
    have e := (graphIn_iff h.trans gq (h.trans _ k _ ik) xq).mp d
    rw [←map_at c₁.family w] at e
    have z := (f _ jn).trans (map_at (c₁.functions _ jn) e)
    exact (graphIn_iff h.trans (h.trans _ uq _ yu) jq xq).mpr (z ▸ (my.2 j jn).2))
  have mv : M.Map V κ Q := ⟨m.1,fun _ a => ⟨h.trans _ uq _ (m.2 _ a).1,(m.2 _ a).2⟩⟩
  refine ⟨_,vq,mv,?_⟩
  intro i ik
  have v := (u _).mp (m.2 _ ik).1
  refine ⟨⟨v.1,fun _ a => ⟨h.trans _ bq _ (v.2 _ a).1,(v.2 _ a).2⟩⟩,?_⟩
  intro j jn
  have jq := h.trans _ (h.trans _ h.nat _ nw) _ jn
  have g := c₁.family.2 _ jn
  have x := (c₁.functions _ jn).2 _ ik
  exact map_at v ((graphIn_iff h.trans (mv.2 _ ik).1 jq x.1).mp (l i ik _ jq _ g.1 _ x.1
    ((graphIn_iff h.trans cq jq g.1).mpr g.2)
    ((graphIn_iff h.trans g.1 (h.trans _ k _ ik) x.1).mpr x.2)))
end Columns
end IU13B1.Neeman
