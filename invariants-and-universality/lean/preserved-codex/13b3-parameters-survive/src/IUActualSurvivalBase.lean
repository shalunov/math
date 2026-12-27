import IUActualSurvivalRestriction
import IUActualSurvivalDecision

/-! Explicit names for pairing, union and Cartesian products. Conditions on
the two entries are synchronized by a common stronger condition. -/

noncomputable section
namespace IU.CardinalFoundation.Survival
open IUActualGroundForcing ZFSet
universe u

set_option maxHeartbeats 1200000
variable {I : Type} {a b c : Fn.{u} I}

theorem DF.prod (ha : DF a) (hb : DF b) :
    DF (I := I) (fun W v => ZFSet.prod (a W v) (b W v)) := by
  apply DF.ext (fun W v => W.base.prod (ha.1 W v) (hb.1 W v))
  simp only [mem_prod]
  apply DP.bex ha.up
  apply DP.bex hb.up.up
  have v := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1)
  exact (v (.inl (.inl (.inr 0)))).eq ((v (.inl (.inr 0))).pair (v (.inr 0)))

def twoName (C x y : ZFSet.{u}) := ZFSet.prod ({x,y} : ZFSet) C

def orderedName (C x y : ZFSet.{u}) := twoName C (twoName C x x) (twoName C x y)

theorem DF.twoName (hc : DF c) (ha : DF a) (hb : DF b) :
    DF (I := I) (fun W v => Survival.twoName (c W v) (a W v) (b W v)) :=
  (ha.upair hb).prod hc

theorem DF.orderedName (hc : DF c) (ha : DF a) (hb : DF b) :
    DF (I := I) (fun W v => Survival.orderedName (c W v) (a W v) (b W v)) :=
  hc.twoName (hc.twoName ha ha) (hc.twoName ha hb)

variable {W : Arena.{u}} (P : InternalForcing W.X) (S : Schemes W)
  {G : Set P.Conditions} (hg : Generic P G)
  {x y K τ η : ZFSet.{u}}

theorem twoName_mem (hx : x ∈ W.X) (hy : y ∈ W.X) :
    twoName P.carrier x y ∈ W.X :=
  W.base.prod (W.base.upair hx hy) P.carrier_mem

theorem orderedName_mem (hx : x ∈ W.X) (hy : y ∈ W.X) :
    orderedName P.carrier x y ∈ W.X :=
  twoName_mem P (twoName_mem P hx hx) (twoName_mem P hx hy)

theorem twoName_hereditary (hx : HereditaryName P x) (hy : HereditaryName P y) :
    HereditaryName P (twoName P.carrier x y) := by
  rw [hereditaryName_iff]
  intro e he
  obtain ⟨z,hz,p,hp,rfl⟩ := mem_prod.mp he
  refine ⟨z,⟨p,hp⟩,rfl,?_⟩
  rcases mem_pair.mp hz with rfl | rfl <;> assumption

theorem orderedName_hereditary (hx : HereditaryName P x) (hy : HereditaryName P y) :
    HereditaryName P (orderedName P.carrier x y) :=
  twoName_hereditary P (twoName_hereditary P hx hx) (twoName_hereditary P hx hy)

include hg in
theorem val_twoName (x y : ZFSet.{u}) :
    val P G (twoName P.carrier x y) = ({val P G x,val P G y} : ZFSet) := by
  obtain ⟨p,hp⟩ := hg.nonempty
  apply ZFSet.ext
  intro z
  rw [mem_val,mem_pair]
  constructor
  · rintro ⟨a,q,h,_,rfl⟩
    rcases mem_pair.mp (pair_mem_prod.mp h).1 with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨x,p,pair_mem_prod.mpr ⟨mem_pair.mpr (.inl rfl),p.prop⟩,hp,rfl⟩
    · exact ⟨y,p,pair_mem_prod.mpr ⟨mem_pair.mpr (.inr rfl),p.prop⟩,hp,rfl⟩

include hg in
theorem val_orderedName (x y : ZFSet.{u}) :
    val P G (orderedName P.carrier x y) = pair (val P G x) (val P G y) := by
  rw [orderedName,val_twoName P hg,val_twoName P hg,val_twoName P hg,pair_eq_singleton,pair]

include S in
/-- For any definable condition test, separate the actual selected name
from a set of potential entries. Only selected keys have to be names. -/
theorem namedSubset (G : Set P.Conditions) [Finite I] (hK : K ∈ W.X)
    (F : ∀ U : Arena.{u}, Val I U → ZFSet.{u} → ZFSet.{u} → Prop)
    (dp : DP (I := I ⊕ Fin 2)
      (fun U v => F U (v ∘ Sum.inl) (v (.inr 0)).val (v (.inr 1)).val))
    (v : Val I W)
    (hn : ∀ x ∈ K, ∀ p : P.Conditions, F W v x p.val → HereditaryName P x)
    (z : ZFSet.{u}) (spec : ∀ t, t ∈ z ↔
      ∃ x ∈ K, ∃ p ∈ G, F W v x p.val ∧ t = val P G x) :
    z ∈ extension P G := by
  let R (U : Arena.{u}) (w : Val I U) (e : ZFSet.{u}) :=
    ∃ a ∈ U.X, ∃ p ∈ U.X, e = pair a p ∧ F U w a p
  have dr : DP (I := I ⊕ Fin 1) (fun U w => R U (w ∘ Sum.inl) (w (.inr 0)).val) := by
    unfold R
    apply DP.exM
    apply DP.exM
    let ρ : I ⊕ Fin 2 → ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1 :=
      Sum.elim (fun j => .inl (.inl (.inl j))) ![.inl (.inr 0),.inr 0]
    exact ((DF.var (.inl (.inl (.inr 0)))).eq
      ((DF.var (.inl (.inr 0))).pair (DF.var (.inr 0)))).and (dp.re ρ)
  obtain ⟨σ,hσ,h⟩ := S.separate R dr v (W.base.prod hK P.carrier_mem)
  have read (e) (he : e ∈ σ) :
      ∃ a ∈ K, ∃ p : P.Conditions, e = pair a p.val ∧ F W v a p.val := by
    obtain ⟨hp,a,_,p,_,rfl,hf⟩ := (h e (W.tr.mem_trans he hσ)).mp he
    obtain ⟨ha,hp'⟩ := pair_mem_prod.mp hp
    exact ⟨a,ha,⟨_,hp'⟩,rfl,hf⟩
  apply (mem_extension P G z).mpr
  refine ⟨σ,hσ,(hereditaryName_iff P σ).mpr ?_,?_⟩
  · intro e he
    obtain ⟨a,ha,p,rfl,hf⟩ := read e he
    exact ⟨a,p,rfl,hn a ha p hf⟩
  · apply ZFSet.ext
    intro t
    rw [spec,mem_val]
    constructor
    · rintro ⟨a,ha,p,hp,hf,rfl⟩
      have h₁ := W.tr.mem_trans ha hK
      have h₂ := P.down P.carrier_mem p.prop
      exact ⟨a,p,(h _ (W.base.pair h₁ h₂)).mpr
        ⟨pair_mem_prod.mpr ⟨ha,p.prop⟩,a,h₁,p.val,h₂,rfl,hf⟩,hp,rfl⟩
    · rintro ⟨a,p,he,hp,rfl⟩
      obtain ⟨b,hb,q,hq,hf⟩ := read _ he
      obtain ⟨e,f⟩ := pair_inj.mp hq
      subst b
      exact ⟨a,hb,p,hp,by rwa [f],rfl⟩

include S in
theorem orderedPool (hx : x ∈ W.X) (hy : y ∈ W.X) :
    ∃ K ∈ W.X, ∀ a ∈ x, ∀ b ∈ y, orderedName P.carrier a b ∈ K := by
  let F (U : Arena.{u}) (v : Val (Fin 1) U) (e z : ZFSet.{u}) :=
    ∃ a ∈ U.X, ∃ b ∈ U.X, e = pair a b ∧ z = orderedName (v 0).val a b
  have dp : DP (I := Fin 1 ⊕ Fin 2) (fun U v =>
      F U (v ∘ Sum.inl) (v (.inr 0)).val (v (.inr 1)).val) := by
    unfold F
    apply DP.exM
    apply DP.exM
    have a := DF.var.{u} (I := ((Fin 1 ⊕ Fin 2) ⊕ Fin 1) ⊕ Fin 1) (.inl (.inr 0))
    have b := DF.var.{u} (I := ((Fin 1 ⊕ Fin 2) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
    exact ((DF.var (.inl (.inl (.inr 0)))).eq (a.pair b)).and
      ((DF.var (.inl (.inl (.inr 1)))).eq ((DF.var (.inl (.inl (.inl 0)))).orderedName a b))
  obtain ⟨K,hK,hs⟩ := S.replace F dp ![⟨_,P.carrier_mem⟩] _ (W.base.prod hx hy) (by
    intro e he
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp he
    have h := W.tr.mem_trans ha hx
    have k := W.tr.mem_trans hb hy
    refine ⟨_, orderedName_mem P h k, ⟨a,h,b,k,rfl,rfl⟩,?_⟩
    rintro z _ ⟨a',_,b',_,ee,rfl⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp ee
    rfl)
  refine ⟨K,hK,fun a ha b hb => ?_⟩
  have h := W.tr.mem_trans ha hx
  have k := W.tr.mem_trans hb hy
  exact (hs _ (orderedName_mem P h k)).mpr
    ⟨_,pair_mem_prod.mpr ⟨ha,hb⟩,a,h,b,k,rfl,rfl⟩

/-- The current condition strengthens a condition on a literal entry. -/
def supports (C O τ x p : ZFSet.{u}) : Prop :=
  ∃ q ∈ C, pair x q ∈ τ ∧ pair p q ∈ O

theorem DP.supports {d e : Fn.{u} I} (hc : DF c) (ho : DF d) (ht : DF e)
    (ha : DF a) (hb : DF b) :
    DP (I := I) (fun W v => Survival.supports (c W v) (d W v) (e W v) (a W v) (b W v)) := by
  unfold Survival.supports
  apply DP.bex hc
  have q := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((ha.up.pair q).mem ht.up).and ((hb.up.pair q).mem ho.up)

theorem entry_support {p q : P.Conditions} (he : pair x q.val ∈ τ) (hle : P.le p q) :
    supports P.carrier P.orderCode τ x p.val := ⟨_,q.prop,he,hle⟩

theorem support_name {p : P.Conditions} (h : supports P.carrier P.orderCode τ x p.val)
    (hn : HereditaryName P τ) : HereditaryName P x := by
  obtain ⟨_,_,he,_⟩ := h
  exact hereditary_child P hn he

include hg in
theorem support_val {p : P.Conditions} (hp : p ∈ G)
    (h : supports P.carrier P.orderCode τ x p.val) : val P G x ∈ val P G τ := by
  obtain ⟨q,hq,he,hle⟩ := h
  exact (mem_val P G _ _).mpr ⟨x,⟨q,hq⟩,he,hg.upward hp hle,rfl⟩

include S hg in
theorem extension_union (hτ : τ ∈ W.X) (hn : HereditaryName P τ) :
    sUnion (val P G τ) ∈ extension P G := by
  let F (U : Arena.{u}) (v : Val (Fin 3) U) (x p : ZFSet.{u}) :=
    ∃ a ∈ U.X, supports (v 0).val (v 1).val (v 2).val a p ∧
      supports (v 0).val (v 1).val a x p
  have dp : DP (I := Fin 3 ⊕ Fin 2) (fun U v =>
      F U (v ∘ Sum.inl) (v (.inr 0)).val (v (.inr 1)).val) := by
    unfold F
    apply DP.exM
    have f := DF.var.{u} (I := (Fin 3 ⊕ Fin 2) ⊕ Fin 1)
    exact (DP.supports (f (.inl (.inl 0))) (f (.inl (.inl 1))) (f (.inl (.inl 2)))
      (f (.inr 0)) (f (.inl (.inr 1)))).and (DP.supports (f (.inl (.inl 0)))
        (f (.inl (.inl 1))) (f (.inr 0)) (f (.inl (.inr 0))) (f (.inl (.inr 1))))
  have pool := W.base.sUnion (W.base.sUnion (W.base.sUnion (W.base.sUnion (W.base.sUnion hτ))))
  refine namedSubset P S G pool F dp ![⟨_,P.carrier_mem⟩,⟨_,P.order_mem⟩,⟨_,hτ⟩] ?_ _ ?_
  · rintro x _ p ⟨a,_,h,k⟩
    exact support_name P (p := p) k (support_name P (p := p) h hn)
  · intro z
    rw [mem_sUnion]
    constructor
    · rintro ⟨t,ht,hz⟩
      obtain ⟨a,q,ha,hq,rfl⟩ := (mem_val P G _ _).mp ht
      obtain ⟨b,r,hb,hr,rfl⟩ := (mem_val P G _ _).mp hz
      obtain ⟨p,hp,l,k⟩ := hg.directed hq hr
      have sub := child_bound ha
      obtain ⟨t,ht,hbt⟩ := mem_sUnion.mp (child_bound hb)
      obtain ⟨u,hu,htu⟩ := mem_sUnion.mp ht
      exact ⟨b,mem_sUnion.mpr ⟨t,mem_sUnion.mpr ⟨u,mem_sUnion.mpr ⟨a,sub,hu⟩,htu⟩,hbt⟩,p,hp,
        ⟨a,P.child_mem hτ ha,entry_support P ha l,entry_support P hb k⟩,rfl⟩
    · rintro ⟨b,_,p,hp,⟨a,_,ht,hb⟩,rfl⟩
      exact ⟨_,support_val P hg hp ht,support_val P hg hp hb⟩

include S hg in
theorem extension_prod (hτ : τ ∈ W.X) (hn : HereditaryName P τ)
    (hη : η ∈ W.X) (hm : HereditaryName P η) :
    ZFSet.prod (val P G τ) (val P G η) ∈ extension P G := by
  let F (U : Arena.{u}) (v : Val (Fin 4) U) (x p : ZFSet.{u}) :=
    ∃ a ∈ U.X, ∃ b ∈ U.X, x = orderedName (v 0).val a b ∧
      supports (v 0).val (v 1).val (v 2).val a p ∧ supports (v 0).val (v 1).val (v 3).val b p
  have dp : DP (I := Fin 4 ⊕ Fin 2) (fun U v =>
      F U (v ∘ Sum.inl) (v (.inr 0)).val (v (.inr 1)).val) := by
    unfold F
    apply DP.exM
    apply DP.exM
    have f := DF.var.{u} (I := ((Fin 4 ⊕ Fin 2) ⊕ Fin 1) ⊕ Fin 1)
    have c := f (.inl (.inl (.inl 0)))
    have o := f (.inl (.inl (.inl 1)))
    have x := f (.inl (.inl (.inr 0)))
    have p := f (.inl (.inl (.inr 1)))
    have a := f (.inl (.inr 0))
    have b := f (.inr 0)
    exact (x.eq (c.orderedName a b)).and
      ((DP.supports c o (f (.inl (.inl (.inl 2)))) a p).and
        (DP.supports c o (f (.inl (.inl (.inl 3)))) b p))
  obtain ⟨K,hK,cover⟩ := orderedPool P S (W.base.sUnion (W.base.sUnion hτ))
    (W.base.sUnion (W.base.sUnion hη))
  refine namedSubset P S G hK F dp
    ![⟨_,P.carrier_mem⟩,⟨_,P.order_mem⟩,⟨_,hτ⟩,⟨_,hη⟩] ?_ _ ?_
  · rintro x _ p ⟨a,_,b,_,rfl,h,k⟩
    exact orderedName_hereditary P (support_name P (p := p) h hn) (support_name P (p := p) k hm)
  · intro z
    rw [mem_prod]
    constructor
    · rintro ⟨u,hu,v,hv,rfl⟩
      obtain ⟨a,q,ha,hq,rfl⟩ := (mem_val P G _ _).mp hu
      obtain ⟨b,r,hb,hr,rfl⟩ := (mem_val P G _ _).mp hv
      obtain ⟨p,hp,l,k⟩ := hg.directed hq hr
      exact ⟨_,cover a (child_bound ha) b (child_bound hb),p,hp,
        ⟨a,P.child_mem hτ ha,b,P.child_mem hη hb,rfl,entry_support P ha l,entry_support P hb k⟩,
        (val_orderedName P hg a b).symm⟩
    · rintro ⟨x,_,p,hp,⟨a,_,b,_,rfl,ht,hb⟩,rfl⟩
      exact ⟨_,support_val P hg hp ht,_,support_val P hg hp hb,val_orderedName P hg a b⟩

include S hg in
theorem extensionBase : GroundBase (extension P G) where
  upair := by
    intro x y hx hy
    obtain ⟨τ,ht,hn,rfl⟩ := (mem_extension P G _).mp hx
    obtain ⟨η,hu,hm,rfl⟩ := (mem_extension P G _).mp hy
    exact (mem_extension P G _).mpr ⟨_,twoName_mem P ht hu,twoName_hereditary P hn hm,
      (val_twoName P hg _ _).symm⟩
  sUnion := by
    intro x hx
    obtain ⟨τ,ht,hn,rfl⟩ := (mem_extension P G _).mp hx
    exact extension_union P S hg ht hn
  prod := by
    intro x y hx hy
    obtain ⟨τ,ht,hn,rfl⟩ := (mem_extension P G _).mp hx
    obtain ⟨η,hu,hm,rfl⟩ := (mem_extension P G _).mp hy
    exact extension_prod P S hg ht hn hu hm

def extensionArena (P : InternalForcing W.X) (S : Schemes W) {G : Set P.Conditions}
    (hg : Generic P G) (R : ZFSet.{u}) : Arena.{u} :=
  ⟨extension P G,val P G R,fun _ hy _ hx => extension_transitive P G hy hx,
    extensionBase P S hg⟩

end IU.CardinalFoundation.Survival
