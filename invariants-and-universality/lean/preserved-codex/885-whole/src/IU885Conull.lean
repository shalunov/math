import IU885TraceGrid
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000


variable {c f μ Q p A B D : M} {a : Amount M}

abbrev Scope (μ Q p : M) :=
  IU845.Scope ωₘ (power ωₘ) μ ∅ₘ (IU851.Join.full (model M)) Q p

theorem sat_null (g : Law c f μ) (ad : AD M) (s : Scope μ Q p)
    (h : Solid A a) (t : Saturated A B) (l : IU845.Diff (power ωₘ) B D) :
    edge μ D ∅ₘ := by
  have z := IU851.Join.host (model M)
  have o := IU851.Join.sameOmega (model M)
  have d := IU845.Borel.diff o (bor_full M) (sat_borel h t) z l
  obtain ⟨x,e⟩ := g.graph.get d
  have law := (g.fair ad).1.1
  suffices v : IU845.EmptySet x from z.emptyEq v s.2.2.2.1 ▸ e
  by_contra ne
  obtain ⟨b,pb,r⟩ := small_recip (law.1.pair e).2 ne
  obtain ⟨m,k,u⟩ := sparse h b
  obtain ⟨T,w⟩ := outside A m
  obtain ⟨bor,S,seq,un,rd,inc⟩ := miss_sequence w
  obtain ⟨y,j⟩ := g.graph.get bor
  have q : code (⟨1,b,pb⟩ : Price M) ∈ₘ y :=
    law.mono z o e j (sat_sub t l h k w) _ (edge_iff.mp r)
  obtain ⟨n,V,i,v,a',m'⟩ := IU845.increasing_test z s law seq inc un j q
  have hn : n ∈ₘ ωₘ := (IU845.Graph.pair seq v).1
  obtain ⟨W,d'⟩ := absent A m n
  have sw : Sub W (power n) := fun _ e => power_spec.mpr ((d' _).mp e).1
  have kn := (k_nat _ hn).power
  obtain ⟨o',pr⟩ := IU822Internal.Fair.twoPower_exists (zf822 M) (nat822.mpr hn)
  obtain rfl : o' = (card (power n)).val := (sizeAt kn).mp ⟨nat822.mp pr.2.1,power_count pr⟩
  apply g.band_bound ad hn (count_power_pos hn) pr (nat822.mp (card W).ok)
    W V i ((sizeAt (Column.k_subset kn sw)).mpr rfl).2 sw ((rd _ _ v).band d') a'
  apply edge_iff.mpr
  exact price_down (t:=⟨1,b,pb⟩) (r:=⟨card W,card (power n),count_power_pos hn⟩)
    (law.1.pair a').2 m' (by change card W * b ≤ 1 * card (power n); rw [one_mul]; exact (u n W hn d').le)

theorem sat_full (g : Law c f μ) (ad : AD M) (s : Scope μ Q p)
    (h : Solid A a) (t : Saturated A B) : edge μ B (IU851.Join.full (model M)) := by
  obtain ⟨D,l⟩ := (IU851.Join.host (model M)).hasDiff (power ωₘ) B
  have b := sat_borel h t
  obtain ⟨x,e⟩ := g.graph.get b
  have eq := cut_erase s.2.2.2.1
    (IU845.Join.diffSplit (g.fair ad).1.1 b.1 l g.full e (sat_null g ad s h t l))
  exact eq ▸ e
