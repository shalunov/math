import IU885Count

/-! Every donor clopen in a chart image has an internal finite level.
The old OpenBound at that level bounds the cap of the same open set. -/
namespace InvariantsUniversality.Internal884.Q885.Transfer
open ZF InvariantsUniversality.Internal884.Bind IU822Internal.DiagProb IU822Internal.Fair
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {c f μ U V A B X n D : M}

theorem BinaryChart.open_image (g : BinaryChart c f) (u : OpenBits ωₘ U) (v : Image f U V) :
    openCantor V := by
  refine ⟨g.in_carrier v,fun s hs => ?_⟩
  obtain ⟨r,j,e⟩ := (v _).mp hs
  obtain ⟨n,m,k⟩ := u.prefix j
  refine ⟨n,nat822.mpr m,fun y b a => ?_⟩
  obtain ⟨x,t⟩ := g.bij.2.2 y ((g.carrier y).mpr b)
  have l := (g.match_iff t e m).mpr a
  exact (v _).mpr ⟨x,k _ (power_spec.mp (g.bij.1.val t).1) (fun i h => (l i h).symm),t⟩

theorem BinaryChart.band_image (g : BinaryChart c f) {q : Price M} (w : wt X q) :
    ∃ n D A, n ∈ₘ ωₘ ∧ Sub D (power n) ∧ Band n D A ∧ Image f A X := by
  obtain ⟨_,b⟩ := w.coded
  obtain ⟨n,m,l⟩ := IU822Internal.Batches.modulus (zf822 M) b
  obtain ⟨D,h⟩ := separation (power n)
    (fun r => ∃ y s, s ∈ₘ X ∧ edge f y s ∧ Restricts y n r) (by iu884_formula)
  obtain ⟨A,t⟩ := make_band n D
  refine ⟨n,D,A,nat822.mp m,fun i k => ((h i).mp k).1,t,fun s => ⟨?_,?_⟩⟩
  · intro a
    obtain ⟨y,e⟩ := g.bij.2.2 _ ((g.carrier _).mpr (b.1.1 _ a))
    have p : cap y n ∈ₘ power n := power_spec.mpr fun i k => ((mem_cap _ _ i).mp k).2
    exact ⟨y,(t _).mpr ⟨power_spec.mp (g.bij.1.val e).1,_,(h _).mpr
      ⟨p,y,s,a,e,mem_cap _ _⟩,mem_cap _ _⟩,e⟩
  · rintro ⟨y,a,e⟩
    obtain ⟨_,r,k,v⟩ := (t y).mp a
    obtain ⟨_,x,z,u,j,o⟩ := (h r).mp k
    apply l z s u ((g.carrier _).mp (g.bij.1.val e).2)
    apply (g.match_iff e j (nat822.mp m)).mp
    intro i p
    exact (and_iff_left p).symm.trans (((v i).symm.trans (o i)).trans (and_iff_left p))

theorem Law.cap (h : Law c f μ) (ad : AD M)
    {k : Amount M} (hk : 0 < k) (e : OpenBound ωₘ U (num 1) k.val)
    (v : Image f U V) : capQ V (⟨1,k,hk⟩ : Price M) := by
  apply cap_iff.mpr
  intro X q w s
  obtain ⟨n,D,A,m,p,b,x⟩ := h.band_image w
  refine h.clopen_cost ad m p b x w hk (e _ _ (nat_sub _ m) (Column.ordinal_finite m) p ?_)
  intro r j a
  obtain ⟨y,u⟩ := h.bij.1.2.1 r (power_spec.mpr j)
  exact (h.bij.inj.read_image v u).mp (s y ((x _).mpr ⟨r,(b r).mpr ⟨j,a⟩,u⟩))

theorem Law.reciprocal_cover (h : Law c f μ) (ad : AD M)
    (a : FairNull ωₘ (fun r => r ∈ₘ B)) (v : Image f B X)
    {k : Amount M} (hk : 0 < k) : coverQ X (⟨1,k,hk⟩ : Price M) := by
  obtain ⟨U,u,j,l⟩ := a k.val (nat822.mp k.ok)
  obtain ⟨V,_,r⟩ := h.bij.inj.image u.1
  refine ⟨V,h.open_image u r,?_,h.cap ad hk l r⟩
  intro y m
  obtain ⟨x,b,e⟩ := (v _).mp m
  exact (r y).mpr ⟨x,j x (power_spec.mp (h.bij.1.val e).1) b,e⟩

theorem Law.null (h : Law c f μ) (ad : AD M)
    (b : IU845.Borel ωₘ (power ωₘ) B) (a : FairNull ωₘ (fun r => r ∈ₘ B)) :
    IU845.At μ B ∅ₘ := by
  obtain ⟨v,e,_⟩ := h.graph.2 B b
  obtain ⟨X,t,u,j⟩ := h.image e
  have ev : v = ∅ₘ := by
    apply no_empty
    intro p z
    obtain ⟨r,_,w⟩ := price_type u.1 j z
    obtain ⟨s,l,d⟩ := below_iff.mp w
    obtain ⟨k,hk,m⟩ := Q.recip_small (lt_of_le_of_lt r.nonneg l)
    exact (d ((h.reciprocal_cover ad a t hk).increase m.le)).elim
  exact ev ▸ e

theorem fair_graph_zero (M : Type u) [lang.Structure M] [ZF M] (ad : AD M) :
    ∃ μ : M, IU845.Fair ωₘ (power ωₘ) (IU851.Join.full (model M)) μ ∧
      ∀ B, IU845.Borel ωₘ (power ωₘ) B → FairNull ωₘ (fun r => r ∈ₘ B) → IU845.At μ B ∅ₘ := by
  obtain ⟨μ,p,_,_,h⟩ := fair_graph M ad
  exact ⟨μ,p,fun _ => h.null ad⟩
end InvariantsUniversality.Internal884.Q885.Transfer
