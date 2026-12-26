import Domains843
open IU844
noncomputable section
namespace IU843FO
universe u
variable {M : IU823FO.Model.{u}}
open IU823FO (N)
open IU842 (G sub mass)
set_option maxRecDepth 5200
set_option maxHeartbeats 1800000

def CoinLink (M : IU823FO.Model.{u}) (m c f coin : M.obj) :=
  Fair M.omega c coin ∧
  (∀ A X v, App coin A v → Preimage f A X → G m X v) ∧
  ∀ X, G m X M.empty → ∃ E, Null coin E ∧ ∀ x y, App f x y → M.mem x X → M.mem y E

theorem coin_link (ad : IU823FO.AD M) {m c f g : M.obj} (hm : Coin M m)
    (iso : CantorIso M.omega (C M) c f g) : ∃ coin, CoinLink M m c f coin := by
  let zf := host M
  let Z := sameZF M
  let Lk := bridge M
  obtain ⟨D,bor⟩ := graph_borel Lk c
  obtain ⟨E,dom,gen⟩ := Lk.sigma (C M)
  obtain ⟨ρ,lr,cm⟩ := Z.forgetComplete (sameAD ad) iso.power hm.1.1
  have lρ := (Lk.law gen.1 dom).2 lr
  obtain ⟨coin,lc,push⟩ := (iso.decMap zf bor gen).push zf bor.1 lρ
  have tr (A X v) (cv : App coin A v) (pre : Preimage f A X) : G m X v :=
    Z.completionBorel lr cm ((push.2 A X v (push.1.domain cv) pre).1 cv)
  have one : MassOne M.omega c coin := by
    obtain ⟨v,ov,xv⟩ := hm.1.2
    obtain ⟨_,a,_,av,_,xa⟩ := cm.2 _ _ xv
    have e := Z.antisymm (lr.1.typed av).1.1 xa
    subst a
    exact ⟨v,(push.2 _ _ _ bor.1.1 iso.dec.pre_full).2 av,(Lk.unit (Lk.real.2 ov.1)).2 ov⟩
  refine ⟨coin,⟨⟨⟨D,bor,lc⟩,one⟩,?_⟩,tr,?_⟩
  · intro i y iw yc
    obtain ⟨x,yx⟩ := iso.enc.1.total yc
    have xy := (iso.inv _ _).2 yx
    have xc := iso.dec.1.domain xy
    obtain ⟨A,ca,_,ba⟩ := Z.clopenCyl x iw (C M)
    let n : N M := ⟨i,iw⟩
    have v := Z.atMass hm.1.1 (Z.compactBorel ba).1
    rw [fair_cyl hm n xc ca] at v
    obtain ⟨r,ar⟩ := lr.1.val (Z.compactBorel ba)
    have er := hm.1.1.1.unique (Z.completionBorel lr cm ar) v (Z.compactBorel ba).1
    rw [er] at ar
    obtain ⟨B,pb,bv⟩ := iso.transferValue zf bor gen lρ push ar
    refine ⟨B,_,?_,bv,dyadic844 n⟩
    intro t
    constructor
    · intro tb
      obtain ⟨u,ua,tu⟩ := (pb t).1 tb
      exact ⟨iso.enc.1.domain tu,(iso.prefixEq _ _ _ _ _ xy ((iso.inv _ _).2 tu) iw).1
        ((ca _).1 ua).2⟩
    · rintro ⟨tc,eq⟩
      obtain ⟨u,tu⟩ := iso.enc.1.total tc
      exact (pb t).2 ⟨u,(ca _).2 ⟨iso.enc.2 _ _ tc tu,
        (iso.prefixEq _ _ _ _ _ xy ((iso.inv _ _).2 tu) iw).2 eq⟩,tu⟩
  · intro X xz
    obtain ⟨_,a,_,av,_,xa⟩ := cm.2 _ _ xz
    obtain ⟨B,pb,bv⟩ := iso.transferValue zf bor gen lρ push av
    exact ⟨B,⟨_,bv,M.empty_spec⟩,fun x y xy xx => (pb y).2 ⟨x,xa _ xx,(iso.inv _ _).1 xy⟩⟩
end IU843FO
