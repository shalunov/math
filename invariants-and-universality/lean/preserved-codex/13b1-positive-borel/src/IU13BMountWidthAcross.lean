import IU13BMountWidthCompact
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
open IU16410.ZFCModel.Bank13B2 IU13B1.RankClock
namespace Derived
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c δ W' : M.obj}
set_option maxHeartbeats 20000000
open RankSets
theorem write_across (a : Inaccessible M δ) (v : levels M δ W)
    (kd : M.mem κ δ) (rd : M.mem ρ δ) (wk : M.mem M.omega κ)
    (el : Elementary M X Y j) (q : FiniteCore M X) (ty : M.isTrans Y)
    (small : Inaccessible M α) (lev : levels M α V) (ka : M.mem κ α)
    (inc : M.sub (M.app V α) X) (jump : M.sub ρ (M.app j κ))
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
  have low := lev.ordinals small.1.1 (at_top _ _) _ ka
  have si := limit_rank_product_object small lev low low i
  have sd := limit_rank_product_object small lev si low d
  obtain ⟨E,u⟩ := table el tx (inc _ (rank_power_mem small lev low)) ρ
  obtain ⟨F,b⟩ := table el tx (inc _ (rank_power_mem small lev si)) J
  obtain ⟨H,t⟩ := table el tx (inc _ (rank_power_mem small lev sd)) A
  have w : Kit M X Y j κ ρ I J D A E F H :=
    ⟨q,el,ty,inc _ low,(ord_mem a.1.1 kd).1,(ord_mem a.1.1 rd).1,jump,i,m,d,p,u,b,t⟩
  obtain ⟨I',i'⟩ := M.cartesian M.omega κ
  obtain ⟨A',a'⟩ := M.cartesian M.omega ρ
  obtain ⟨D',d'⟩ := M.cartesian M.omega (M.power (M.power I'))
  obtain ⟨K,bk⟩ := book M j ρ D' A'
  have wn := rank_omega_mem a v
  have key := pwr (pwr (limit_rank_product_object a v wn kn i'))
  have pl := rank_power_mem small lev (rank_power_mem small lev
    (limit_rank_product_object small lev (rank_omega_mem small lev) low i'))
  have cl : HasLists M X (M.power (M.power I')) :=
    fun _ seq => inc _ (initial_lists small.2.2.1 small.2.1 lev pl _ seq)
  have f n (nw : M.mem n M.omega) := fixed n ((ord_mem a.1.1 kd).1 _ wk _ nw)
  exact ⟨_,_,_,_,kn,rn,rank_map_mem a v (pwr kn) (pwr rn) u.map,
    rank_map_mem a v (pwr i₀) (pwr j₀) b.map,rank_map_mem a v (pwr d₀) (pwr a₀) t.map,
    book_inside a v (limit_rank_product_object a v wn key d') (limit_rank_product_object a v wn rn a') bk,
    ⟨u.local_power tn (pwr kn) (pwr rn),_,_,i,m,b.local_power tn (pwr i₀) (pwr j₀)⟩,
    w.boolean,w.normal,w.cylinders f d' i' a' (inc _ pl) bk,
    w.compact_complete f d' bk (inc _ pl) cl lst (initial_lists a.2.2.1 a.2.1 v kn),_,_,_,_,w⟩


end Derived
end IU13B1.Neeman
