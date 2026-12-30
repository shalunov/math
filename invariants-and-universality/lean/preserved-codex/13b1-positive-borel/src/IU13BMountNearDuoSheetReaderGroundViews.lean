import IU13BMountNearDuoSheetReaderBookView
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
theorem ground_views (inc : Inaccessible M δ) (lev : levels M δ W)
    (sub : M.sub (M.app W δ) U) : LayerViews M U M.omega (M.app W δ) := by
  intro X xx Y _ j _ jm ρ rr
  obtain ⟨D,keys⟩ := M.cartesian M.omega X
  obtain ⟨A,stock⟩ := M.cartesian M.omega ρ
  obtain ⟨K,kb⟩ := Derived.book M j ρ D A
  have om := Rule5.rank_omega_mem inc lev
  have dd := Rule5.limit_rank_product_object inc lev om xx keys
  have aa := Rule5.limit_rank_product_object inc lev om rr stock
  have pp := Rule5.rank_power_mem inc lev (Rule5.rank_power_mem inc lev aa)
  obtain ⟨I,prod⟩ := M.cartesian D (M.power (M.power A))
  have ii := Rule5.limit_rank_product_object inc lev dd pp prod
  have kk := Rule5.rank_subset_mem lev ii (show M.sub K I from fun _ h => (prod _).mpr (kb.1 _ h))
  have tr := lev.trans inc.1.1 (at_top _ _)
  refine ⟨K,kk,?_,?_⟩
  · intro n nw S sx
    have q := (keys _).mpr ⟨_,_,nw,sx,rfl⟩
    obtain ⟨B,b⟩ := M.cut (M.power A) (push n (push ρ (M.env (M.app j S))))
      (fun s => M.Map (s 0) (s 1) (s 2) ∧ M.mem (s 0) (s 3)) (by sets16410)
    change ∀ t, M.mem t B ↔ M.mem t (M.power A) ∧ M.Map t n ρ ∧ M.mem t (M.app j S) at b
    have v t := (b t).trans (and_iff_right_of_imp (fun a => Calculus.row_bound stock nw a.1))
    have bp := (M.laws.power_spec _ _).mpr (show M.sub B (M.power A) from fun _ a => ((b _).mp a).1)
    exact ⟨_,sub _ (tr _ dd _ q),rfl,B,sub _ (tr _ pp _ bp),
      (kb.2 _ _ q bp).mpr ⟨_,_,_,rfl,(jm.2 _ sx).2,v⟩⟩
  rintro n _ S _ _ _ rfl B _ z
  obtain ⟨_,_,a,b,h⟩ := kb.1 _ z
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) h
  obtain ⟨_,_,_,v,g,p⟩ := (kb.2 _ _ a b).mp z
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) v
  obtain ⟨_,_,_,m,u⟩ := (keys _).mp a
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) u
  refine ⟨m,?_⟩
  intro C _ sc t _
  rw [←map_at jm g] at p
  rw [←map_at jm sc]
  exact p _
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
