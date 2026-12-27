import VariableDecoder1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Canonical
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {n P ord h j s a t k i l b w v u : S.{u}} {keys : List S.{u}}

variable {arg y : S.{u}}

theorem allSlotsIff (down : ∀ n ∈ O, Normalize.sub n O) (q : Positions V N n P ord keys) :
    AllSlots H C P h j s a t ↔ H.compatibleAt C keys h j s a t := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · exact fun z l hl => z l ((q.cover down l).mpr ⟨l,hl,.refl _⟩)
  intro z l hl k hk
  obtain ⟨l',hl',e⟩ := (q.cover down l).mp hl
  obtain ⟨x,hx,r⟩ := z _ hl' k hk
  exact ⟨_,hx,slotCongr e.symm r⟩

theorem traceReadIff (c : Frame V m) (down : ∀ n ∈ O, Normalize.sub n O)
    (q : Positions V N n P ord keys) :
    TraceRead H C N n P ord h t k ↔ H.read C keys h t k := by
  constructor
  · rintro ⟨j,hj,s,hs,a,ha,r,u,hu,g,b⟩
    exact ⟨_,hj,_,hs,_,ha,(allSlotsIff down q).mp r,u,hu,(wordOfTrace q g).2,b⟩
  rintro ⟨j,hj,s,hs,a,ha,r,u,hu,g,b⟩
  exact ⟨_,hj,_,hs,_,ha,(allSlotsIff down q).mpr r,u,hu,traceOfWord c down q hu g,b⟩

theorem rawBitIff (c : Frame V m) (down : ∀ n ∈ O, Normalize.sub n O)
    (q : Positions V N n P ord keys) (hp : P ∈ V) (hh : h ∈ V) (ht : t ∈ V)
    (ft : SetFunction P K t) (fg : SetFunction n K arg) (p : Reindexed n P K ord t arg)
    (hk : k ∈ O) : RawBit H C N n P ord h arg k ↔ H.read C keys h t k := by
  constructor
  · rintro ⟨_,t',ht',ft',p',r⟩
    have e := graphEq (backGraph q.order ft' p') (backGraph q.order ft p)
    have hL : ∀ i ∈ keys, i ∈ V := fun i hi =>
      c.down hp ((q.cover down _).mpr ⟨i,hi,.refl _⟩)
    have d : Relation c (H.read C keys h) := fun a b => H.readD C hL (con c hh) a b
    exact (d.congr ht' (c.down C.omega hk) e (.refl k)).mp ((traceReadIff c down q).mp r)
  exact fun r => ⟨fg,t,ht,ft,p,(traceReadIff c down q).mpr r⟩

theorem rawOutputIff (c : Frame V m) (down : ∀ n ∈ O, Normalize.sub n O)
    (q : Positions V N n P ord keys) (hp : P ∈ V) (hh : h ∈ V) (ht : t ∈ V)
    (ft : SetFunction P K t) (fg : SetFunction n K arg) (p : Reindexed n P K ord t arg) :
    RawOutput H C N n P ord h arg y ↔ H.output C keys h t y :=
  ⟨fun g k hk => (g k hk).trans (rawBitIff c down q hp hh ht ft fg p hk),
   fun g k hk => (g k hk).trans (rawBitIff c down q hp hh ht ft fg p hk).symm⟩

theorem defaultZero (c : Frame V m) (down : ∀ n ∈ O, Normalize.sub n O)
    (q : Positions V N n P ord keys) (hp : P ∈ V) (hh : h ∈ V) (ht : t ∈ V)
    (ft : SetFunction P K t) (fg : SetFunction n K arg) (p : Reindexed n P K ord t arg)
    (hy : y ∈ Rl) (out : RawOutput H C N n P ord h arg y) (bad : ¬H.compatible C keys h t) :
    ∀ z, z ∉ y :=
  H.incompatible C c hy ((rawOutputIff c down q hp hh ht ft fg p).mp out) bad

end IU1795.Ordinary.Canonical
end
