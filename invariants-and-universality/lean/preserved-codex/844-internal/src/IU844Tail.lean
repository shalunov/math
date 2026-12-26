import IU844Ideal

/-! Internal passage from finite miss estimates to the exact positive-index test. -/
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c Y q τ coin F : M}
set_option maxHeartbeats 4200000

def TailLevel (w F n U : M) : Prop :=
  ∀ p, p ∈ᵐ U ↔ ∃ i V, i ∈ᵐ w ∧ Sub n i ∧ App F i V ∧ p ∈ᵐ V

def InitialTail (c F n j t H : M) : Prop :=
  ∀ r, r ∈ᵐ H ↔ r ∈ᵐ c ∧ ∃ i V, i ∈ᵐ j ∧ Sub n i ∧ App F i V ∧ App V r t

def InfinitelyOften (w F r t : M) : Prop :=
  ∀ n, n ∈ᵐ w → ∃ i V, i ∈ᵐ w ∧ Sub n i ∧ App F i V ∧ App V r t

theorem TailLevel.pair {n U r t : M} (h : TailLevel w F n U) :
    App U r t ↔ ∃ i V, i ∈ᵐ w ∧ Sub n i ∧ App F i V ∧ App V r t := by
  constructor
  · rintro ⟨p,hp,ho⟩
    obtain ⟨i,V,hi,hn,hf,hv⟩ := (h p).1 hp
    exact ⟨i,V,hi,hn,hf,p,hv,ho⟩
  · rintro ⟨i,V,hi,hn,hf,p,hv,ho⟩
    exact ⟨p,(h p).2 ⟨i,V,hi,hn,hf,hv⟩,ho⟩

theorem TailLevel.isOpen {n U : M} (h : TailLevel w F n U)
    (op : ∀ i V, i ∈ᵐ w → App F i V → OpenSquare w c V) : OpenSquare w c U := by
  constructor
  · intro p hp
    obtain ⟨i,V,hi,_,hv,hp'⟩ := (h p).1 hp
    exact (op i V hi hv).1 p hp'
  · intro r t hr ht hrt
    obtain ⟨i,V,hi,hn,hv,hV⟩ := h.pair.mp hrt
    obtain ⟨a,b,ha,hb,read⟩ := (op i V hi hv).2 r t hr ht hV
    exact ⟨a,b,ha,hb,fun s u hs hu hrs htu =>
      h.pair.mpr ⟨i,V,hi,hn,hv,read s u hs hu hrs htu⟩⟩

theorem PrefixEq.refl (r n : M) : PrefixEq r r n := fun _ _ _ => Iff.rfl

theorem OpenSquare.open_horizontal {U t H : M} (h : OpenSquare w c U) (ht : t ∈ᵐ c)
    (hH : Horizontal c U t H) : OpenSet w c H := by
  refine ⟨fun r hr => ((hH r).1 hr).1,?_⟩
  intro r hr
  obtain ⟨hrc,hu⟩ := (hH r).1 hr
  obtain ⟨i,j,hi,_,hp⟩ := h.2 r t hrc ht hu
  exact ⟨i,hi,fun s hs hsr => (hH s).2 ⟨hs,hp s t hs ht hsr (.refl _ _)⟩⟩

/-- Read the budget coherently at every finite cutoff, without a choice of
a sequence of measure values. -/
def UniformTailBudget (w c coin F : M) : Prop :=
  ∀ n, n ∈ᵐ w → InhabitedSet n → ∃ d, Dyadic w n d ∧
    ∀ j t H, j ∈ᵐ w → t ∈ᵐ c → InitialTail c F n j t H →
      ∃ a, App coin H a ∧ Sub a d

theorem TailLevel.paid {n U : M} (h : TailLevel w F n U) (zf : ZF M)
    (hw : Omega w) (hf : Fair w c coin)
    (op : ∀ i V, i ∈ᵐ w → App F i V → OpenSquare w c V)
    (budget : UniformTailBudget w c coin F) (hn : n ∈ᵐ w) (pos : InhabitedSet n) :
    Level w c coin n U := by
  have ho := h.isOpen op
  refine ⟨ho,?_⟩
  intro t ht
  obtain ⟨D,hD,law⟩ := hf.1.1
  obtain ⟨d,hd,pay⟩ := budget n hn pos
  obtain ⟨H,hH⟩ := zf.sep (fun r => App U r t) c (by inside)
  have oh := ho.open_horizontal ht hH
  obtain ⟨a,ha⟩ := law.2.1.total (hD.2.1 H oh)
  refine ⟨H,a,d,hH,ha,hd,?_⟩
  let R := fun j r => ∃ i V, i ∈ᵐ j ∧ Sub n i ∧ App F i V ∧ App V r t
  have dR : Internal₂ R := by
    intro α x y hx hy
    unfold R Sub
    inside
  obtain ⟨f,hf',rep⟩ := zf.boundedGraph R w c dR
  have read : ∀ j A, j ∈ᵐ w → App f j A → InitialTail c F n j t A :=
    fun j A hj hA => (rep j hj A).1 hA
  have mf : Maps f w D := by
    refine ⟨hf',?_⟩
    intro j A hj hA
    obtain ⟨b,hb,_⟩ := pay j t A hj ht (read j A hj hA)
    exact law.2.1.domain hb
  have inc : Increasing w f := by
    intro i j A B hij hj hA hB r hr
    obtain ⟨hrc,k,V,hk,hs,hv,hp⟩ := (read i A (hf'.domain hA) hA r).1 hr
    exact (read j B hj hB r).2 ⟨hrc,k,V,zf.transitiveNat hw hj i hij k hk,hs,hv,hp⟩
  have un : SeqUnion w f H := by
    intro r
    rw [hH r,h.pair]
    constructor
    · rintro ⟨hr,k,V,hk,hs,hv,hp⟩
      obtain ⟨j,s,hj⟩ := hw.1.2 k hk
      obtain ⟨A,hA⟩ := hf'.total hj
      exact ⟨j,A,hj,hA,(read j A hj hA r).2 ⟨hr,k,V,s.mem,hs,hv,hp⟩⟩
    · rintro ⟨j,A,hj,hA,hr⟩
      obtain ⟨hrc,k,V,hk,hs,hv,hp⟩ := (read j A hj hA r).1 hr
      exact ⟨hrc,k,V,zf.natSub hw hj k hk,hs,hv,hp⟩
  intro r hr
  obtain ⟨j,A,b,hj,hA,hb,hrb⟩ := (law.2.2.2.2.2 f H a mf inc un ha r).1 hr
  obtain ⟨e,he,p⟩ := pay j t A hj ht (read j A hj hA)
  obtain rfl := law.2.1.unique hb he
  exact p r hrb

theorem tailTest (zf : ZF M) (hw : Omega w) (hf : Fair w c coin)
    (op : ∀ i V, i ∈ᵐ w → App F i V → OpenSquare w c V)
    (budget : UniformTailBudget w c coin F) :
    ∃ T, Test w c coin T ∧ ∀ n U, App T n U → TailLevel w F n U := by
  obtain ⟨I,hI⟩ := zf.sep InhabitedSet w (by unfold InhabitedSet; inside)
  obtain ⟨p,hp⟩ := zf.product c c
  let R := fun n u => ∃ i V, i ∈ᵐ w ∧ Sub n i ∧ App F i V ∧ u ∈ᵐ V
  have dR : Internal₂ R := by
    intro α x y hx hy
    unfold R Sub
    inside
  obtain ⟨T,hT,rep⟩ := zf.boundedGraph R I p dR
  have read : ∀ n U, App T n U → TailLevel w F n U := by
    intro n U ht u
    rw [(rep n (hT.domain ht) U).1 ht u]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨i,V,hi,_,a,b⟩ := h
    exact (hp u).2 ((op i V hi a).1 u b)
  refine ⟨T,⟨I,hI,hT,?_⟩,read⟩
  intro n U hn hu
  obtain ⟨h,he⟩ := (hI n).1 hn
  exact (read n U hu).paid zf hw hf op budget h he

/-- Exact miss limsup, with the zero-level omission accounted for. -/
theorem infinitelySmall (zf : ZF M) (hw : Omega w) (hf : Fair w c coin)
    (hz : RawZero w c coin q τ)
    (op : ∀ i V, i ∈ᵐ w → App F i V → OpenSquare w c V)
    (budget : UniformTailBudget w c coin F) :
    ∃ r A, r ∈ᵐ c ∧ Small q τ A ∧
      ∀ t, t ∈ᵐ A ↔ t ∈ᵐ c ∧ InfinitelyOften w F r t := by
  obtain ⟨T,hT,read⟩ := tailTest zf hw hf op budget
  obtain ⟨r,A,hr,hA,hs⟩ := hz.fresh zf hw hf hT
  obtain ⟨I,hI,g,_⟩ := hT
  refine ⟨r,A,hr,hs,fun t => (hA t).trans (and_congr_right fun _ => ?_)⟩
  constructor
  · intro h n hn
    obtain ⟨j,s,hj⟩ := hw.1.2 n hn
    obtain ⟨U,hu⟩ := g.total ((hI j).2 ⟨hj,n,s.mem⟩)
    obtain ⟨i,V,hi,hji,hf',hv⟩ := (read j U hu).pair.mp (h j U hu)
    exact ⟨i,V,hi,s.sub.trans hji,hf',hv⟩
  · intro h n U hu
    exact (read n U hu).pair.mpr (h n ((hI n).1 (g.domain hu)).1)

end IU844
