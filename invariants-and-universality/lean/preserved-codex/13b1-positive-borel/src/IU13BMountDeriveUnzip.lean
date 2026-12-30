import IU13BMountDeriveSquareBound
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

namespace Derived
variable {I' J' D' C' B' d m a' b' n' δ γ : M.obj}

theorem unzip_labels (sq : M.Product κ κ I) (f : M.Map g I κ) (i : M.InjOn g I) :
    ∃ l r, M.Map l κ κ ∧ M.Map r κ κ ∧ ∀ a b t, M.atPair g (M.ordered a b) t →
      M.mem a κ → M.mem b κ → M.atPair l t a ∧ M.atPair r t b := by
  classical
  obtain ⟨L,le⟩ := M.relate κ κ (M.env g)
    (fun s => ∀ z a b, z = M.ordered a b → M.atPair (s 2) z (s 0) → s 1 = a) (by sets16410)
  obtain ⟨R,re⟩ := M.relate κ κ (M.env g)
    (fun s => ∀ z a b, z = M.ordered a b → M.atPair (s 2) z (s 0) → s 1 = b) (by sets16410)
  have compatible (t) (ht : M.mem t κ) :
      ∃ x y, M.mem x κ ∧ M.mem y κ ∧
        ∀ a b, M.atPair g (M.ordered a b) t → x = a ∧ y = b := by
    by_cases p : ∃ a b, M.atPair g (M.ordered a b) t
    · obtain ⟨x,y,xy⟩ := p
      have u := (pair_domain f xy).1
      have eq (a b) (q : M.atPair g (M.ordered a b) t) : x = a ∧ y = b :=
        ordered_inj (M := M) (i _ _ u (pair_domain f q).1 ((map_at f xy).trans (map_at f q).symm))
      obtain ⟨a,b,ak,bk,e⟩ := (sq _).mp u
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      exact ⟨x,y,ak,bk,eq⟩
    exact ⟨t,t,ht,ht,fun a b q => False.elim (p ⟨a,b,q⟩)⟩
  obtain ⟨l,lm,lt⟩ := select le fun t ht => by
    obtain ⟨x,_,xk,_,c⟩ := compatible t ht
    exact ⟨x,xk,fun z a b e p => (c a b (e ▸ p)).1⟩
  obtain ⟨r,rm,rt⟩ := select re fun t ht => by
    obtain ⟨_,y,_,yk,c⟩ := compatible t ht
    exact ⟨y,yk,fun z a b e p => (c a b (e ▸ p)).2⟩
  refine ⟨l,r,lm,rm,?_⟩
  intro a b t g₀ _ _
  have ht := (pair_domain f g₀).2
  exact ⟨(lt t ht _ a b rfl g₀) ▸ (lm.2 _ ht).2,(rt t ht _ a b rfl g₀) ▸ (rm.2 _ ht).2⟩

end Derived
end IU13B1.Neeman
