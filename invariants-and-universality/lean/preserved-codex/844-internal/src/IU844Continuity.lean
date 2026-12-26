import IU844BitReader
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b D H code μ r s t u f g n j x y k i d A V E : M}
set_option maxHeartbeats 27000000
set_option maxRecDepth 7600

def Reach (w c D code μ n d : M) : Prop :=
  ∀ t k, t ∈ᵐ c → Address w D code μ t n k → k ∈ᵐ d

namespace Reader
variable (a : Reader w c b D H code μ)
include a

theorem reach (nw : n ∈ᵐ w) : ∃ d, d ∈ᵐ w ∧ Reach w c D code μ n d := by
  let R := fun t k => Address w D code μ t n k
  have dr : Internal₂ R := fun ht hk => FO.address w D code μ ht (FO.const n) hk
  have lb : LocallyBounded w c R := by
    intro t tc
    obtain ⟨k,pk,_⟩ := a.addr tc nw
    obtain ⟨l,sl,lw⟩ := a.hw.1.2 k pk.value
    obtain ⟨i,mi⟩ := a.mm.1.total nw
    refine ⟨i,l,a.mm.2 n i nw mi,lw,?_⟩
    intro u j uc tu pj
    exact (a.addr uc nw).unique (a.move pk mi tu) pj ▸ sl.mem
  exact lb.uniform a.zf a.hw ⟨b,a.tb,a.cb⟩ dr

theorem radii (nw : n ∈ᵐ w) :
    ∃ d, d ∈ᵐ w ∧ ∀ j, j ∈ᵐ n → ∃ i, App μ j i ∧ Sub i d ∧ Reach w c D code μ j d := by
  let R := fun j x => ∃ i, App μ j i ∧ Sub i x ∧ Reach w c D code μ j x
  have dr : Internal₂ R := by
    intro α j x hj hx
    unfold R Reach Sub
    repeat' first | apply FO.address | in_step
  have tt : ∀ j, j ∈ᵐ n → ∃ x, x ∈ᵐ w ∧ R j x := by
    intro j jn
    have jw := a.zf.natSub a.hw nw j jn
    obtain ⟨i,mi⟩ := a.mm.1.total jw
    obtain ⟨v,vw,hit⟩ := a.reach jw
    obtain ⟨x,xw,ix,vx⟩ := a.zf.upper a.hw (a.mm.2 j i jw mi) vw
    exact ⟨x,xw,i,mi,ix,fun t k tc pk => vx k (hit t k tc pk)⟩
  obtain ⟨d,dw,bd⟩ := a.zf.finiteBound a.hw nw R dr tt
  refine ⟨d,dw,?_⟩
  intro j jn
  obtain ⟨x,xd,i,mi,ix,reach⟩ := bd j jn
  have le := a.zf.transitiveNat a.hw dw x xd
  exact ⟨i,mi,ix.trans le,fun t k tc pk => le k (reach t k tc pk)⟩

theorem continuous (nw : n ∈ᵐ w) :
    ∃ d, d ∈ᵐ w ∧ ∀ r s f g t u x y,
      r ∈ᵐ c → Decoder w c D code μ r f → Decoder w c D code μ s g →
      App f t x → App g u y → PrefixEq r s d → PrefixEq t u d → PrefixEq x y n := by
  obtain ⟨d,dw,rad⟩ := a.radii nw
  refine ⟨d,dw,?_⟩
  intro r s f g t u x y rc p q tx uy rs tu j jn v
  obtain ⟨i,mi,id',reach⟩ := rad j jn
  have jw := a.zf.natSub a.hw nw j jn
  have tc := p.1.1.domain tx
  have uc := q.1.1.domain uy
  have gx := ((a.cb x).1 (p.1.2 t x tc tx)).1
  have gy := ((a.cb y).1 (q.1.2 u y uc uy)).1
  obtain ⟨k,pk,_⟩ := a.addr tc jw
  obtain ⟨z,kz⟩ := ((a.cb r).1 rc).1.total pk.value
  have xz := p.2 _ _ tx j k z jw pk kz
  have yz := q.2 _ _ uy j k z jw (a.move pk mi (tu.shorten id')) ((rs k (reach _ _ tc pk) z).1 kz)
  exact ⟨fun h => gx.unique xz h ▸ yz,fun h => gy.unique yz h ▸ xz⟩

theorem measurable (bor : Borel w c E) (rc : r ∈ᵐ c)
    (p : Decoder w c D code μ r f) : BorelMap c E f := by
  refine BorelMap.of_open a.zf bor p.1 ?_
  intro A X op pre
  refine bor.2.1 X ⟨fun t xt => p.1.1.domain ((pre t).1 xt).choose_spec.2,?_⟩
  intro t xt
  obtain ⟨x,xa,tx⟩ := (pre t).1 xt
  obtain ⟨n,nw,near⟩ := op.2 x xa
  obtain ⟨d,dw,cont⟩ := a.continuous nw
  refine ⟨d,dw,?_⟩
  intro u uc tu
  obtain ⟨y,uy⟩ := p.1.1.total uc
  exact (pre u).2 ⟨y,near y (p.1.2 _ _ uc uy)
    (cont _ _ _ _ _ _ _ _ rc p p tx uy (.refl _ _) tu),uy⟩

end Reader
end IU844
