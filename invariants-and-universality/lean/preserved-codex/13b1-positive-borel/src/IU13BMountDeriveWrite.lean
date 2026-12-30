import IU13BMountDeriveRoom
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

open IU16410.ZFCModel.Bank13B2
structure Written (M : ZFCModel.{0}) (X Y j N κ ρ E F H K : M.obj) : Prop where
  crit : M.mem κ N
  supp : M.mem ρ N
  unary : M.mem E N
  binary : M.mem F N
  ternary : M.mem H N
  book : M.mem K N
  domains : Issued M N κ ρ E F
  boolean : Cube M κ ρ E F H
  normal : OrderProjection M κ ρ F H
  cylinders : Cylinders M κ ρ F K
  complete : StageComplete M N κ ρ K
  kit : ∃ I J D A, Kit M X Y j κ ρ I J D A E F H

theorem write (a : Inaccessible M δ) (v : levels M δ W)
    (kd : M.mem κ δ) (rd : M.mem ρ δ) (wk : M.mem M.omega κ)
    (el : Elementary M X Y j) (q : FiniteCore M X) (ty : M.isTrans Y)
    (inc : M.sub (M.app W δ) X) (jump : M.sub ρ (M.app j κ))
    (fixed : ∀ n, M.mem n κ → M.app j n = n) (lst : HasLists M Y ρ) :
    ∃ E F H K, Written M X Y j (M.app W δ) κ ρ E F H K := by
  have kn := v.ordinals a.1.1 (at_top _ _) _ kd
  have rn := v.ordinals a.1.1 (at_top _ _) _ rd
  have tx := q.trans
  have tn := v.trans a.1.1 (at_top _ _)
  obtain ⟨I,i⟩ := M.cartesian κ κ
  obtain ⟨J,m⟩ := M.cartesian ρ ρ
  obtain ⟨D,d⟩ := M.cartesian I κ
  obtain ⟨A,p⟩ := M.cartesian J ρ
  have i₀ := limit_rank_product_object a v kn kn i
  have j₀ := limit_rank_product_object a v rn rn m
  have d₀ := limit_rank_product_object a v i₀ kn d
  have a₀ := limit_rank_product_object a v j₀ rn p
  have pwr := fun {x : M.obj} (h : M.mem x (M.app W δ)) => rank_power_mem a v h
  obtain ⟨E,u⟩ := table el tx (inc _ (pwr kn)) ρ
  obtain ⟨F,b⟩ := table el tx (inc _ (pwr i₀)) J
  obtain ⟨H,t⟩ := table el tx (inc _ (pwr d₀)) A
  have w : Kit M X Y j κ ρ I J D A E F H :=
    ⟨q,el,ty,inc _ kn,(ord_mem a.1.1 kd).1,(ord_mem a.1.1 rd).1,jump,i,m,d,p,u,b,t⟩
  obtain ⟨I',i'⟩ := M.cartesian M.omega κ
  obtain ⟨A',a'⟩ := M.cartesian M.omega ρ
  obtain ⟨D',d'⟩ := M.cartesian M.omega (M.power (M.power I'))
  obtain ⟨K,bk⟩ := book M j ρ D' A'
  have wn := rank_omega_mem a v
  have key := pwr (pwr (limit_rank_product_object a v wn kn i'))
  have f n (nw : M.mem n M.omega) := fixed n ((ord_mem a.1.1 kd).1 _ wk _ nw)
  exact ⟨_,_,_,_,kn,rn,rank_map_mem a v (pwr kn) (pwr rn) u.map,
    rank_map_mem a v (pwr i₀) (pwr j₀) b.map,rank_map_mem a v (pwr d₀) (pwr a₀) t.map,
    book_inside a v (limit_rank_product_object a v wn key d') (limit_rank_product_object a v wn rn a') bk,
    ⟨u.local_power tn (pwr kn) (pwr rn),_,_,i,m,b.local_power tn (pwr i₀) (pwr j₀)⟩,
    w.boolean,w.normal,w.cylinders f d' i' a' (inc _ key) bk,
    w.complete f d' bk inc lst (initial_lists a.2.2.1 a.2.1 v kn),_,_,_,_,w⟩

end Derived
end IU13B1.Neeman
