import IU13BMountLosIdentify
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

namespace Los
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}

theorem selects_at_cut (cut : RegularCut M Y θ J L) (p : Local M Y)
    (w : M.mem M.omega θ) (kl : M.mem κ L) (small : NoCofinalMap M Y κ θ) :
    Selects M L κ := by
  intro n nw U c D gen i hi C cols
  have ly := cut.inner
  have a := cut.relative_local p w
  have yl := p.trans _ ly
  have cy := yl _ (a.rows _ nw _ cols.family)
  have iy := p.trans _ (p.trans _ p.nat _ nw) _ hi
  obtain ⟨K,q,g⟩ := p.truth_closed nw ly c
  have dy := (g _ _ (gen _ q)).1
  have rows : ∀ t, M.mem t D → M.Map t n L := by
    obtain ⟨B,b⟩ := M.cartesian (M.power U) (M.power U)
    obtain ⟨_,_,u,_,e⟩ := (b _).mp (gen _ (full_product_is_closed c c b))
    obtain ⟨rfl,_⟩ := ordered_inj (M := M) e
    exact fun t td => (c _).mp ((M.laws.power_spec _ _).mp u _ td)
  have gy k (hk : M.mem k κ) := p.trans _ (yl _ kl) _ hk
  obtain ⟨f,fy,m,choice⟩ := p.choice _ (pick_adm M) _ (yl _ kl) _ ly _
      (p.ordered dy (p.ordered cy iy)) (by
    intro k hk
    by_cases e : ∃ y, M.mem y Y ∧ Hit M Y D C i k y
    · obtain ⟨y,yh,v⟩ := e
      have h := (hit p ly cy dy iy (gy _ hk) cols nw yh rows).mp v
      obtain ⟨t,_,mt,gt,_⟩ := h
      exact ⟨_,(pair_domain mt gt).2,(unpack p cy dy iy).mpr (fun _ => v)⟩
    exact ⟨_,a.nat,(unpack p cy dy iy).mpr (fun v => (e v).elim)⟩)
  have fl := cut.partial_graph p w kl small fy (D := κ)
    ⟨fun _ h => h,LevyGraph.of_map m⟩
  apply resolve cols hi fl m
  rintro k hk ⟨y,yl',v⟩
  exact (hit p ly cy dy iy (gy _ hk) cols nw (yl _ (m.2 _ hk).1) rows).mp
    ((unpack p cy dy iy).mp (choice _ hk) ⟨_,yl _ yl',
      (hit p ly cy dy iy (gy _ hk) cols nw (yl _ yl') rows).mpr v⟩)

theorem embedding_at_cut (cut : RegularCut M Y θ J L) (p : Local M Y)
    (w : M.mem M.omega θ) (small : NoCofinalMap M Y κ θ)
    (pl : Plane M L κ Λ E F H T R P G) (dec : Decoder M L κ Λ E F l r)
    (al : M.mem a Λ) :
    ∃ i, Elementary M L P i ∧ Constants M L κ G a P i := by
  obtain ⟨i,c⟩ := pl.constants al
  exact ⟨i,elementary pl dec (selects_at_cut cut p w pl.crit small) al c,c⟩
end Los
end IU13B1.Neeman
