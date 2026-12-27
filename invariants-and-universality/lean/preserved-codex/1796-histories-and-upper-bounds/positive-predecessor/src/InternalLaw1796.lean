import CopyGuest1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

/-- Relational formulas for the internal laws. There are no evaluations
    of the arbitrary total operation app off a graph's domain. -/
def Laws (M : ZFCModel.{0}) (A m e i : M.obj) : Prop :=
  M.mem e A ∧ (∃ P, M.Product A A P ∧ M.Map m P A) ∧ M.Map i A A ∧
  (∀ x y z u v w, M.mem x A → M.mem y A → M.mem z A → Mult M m x y u →
    Mult M m y z v → Mult M m u z w → Mult M m x v w) ∧
  (∀ x, M.mem x A → Mult M m e x x ∧ Mult M m x e x) ∧
  ∀ x y, M.mem x A → M.atPair i x y → Mult M m y x e ∧ Mult M m x y e

theorem dLaws (M : ZFCModel.{0}) (A m e i : Nat) :
    M.D (fun s => Laws M (s A) (s m) (s e) (s i)) := by
  unfold Laws Mult Sets.Product
  sets16410

theorem laws : Laws M G.carrier G.mul G.id G.inv := by
  refine ⟨G.unit_mem,G.binary,G.unary,?_,?_,?_⟩
  · intro x y z u v w hx hy hz a b c
    obtain rfl := (mult_iff G hx hy).mp a
    obtain rfl := (mult_iff G hy hz).mp b
    obtain rfl := (mult_iff G (product_mem G hx hy) hz).mp c
    exact (mult_iff G hx (product_mem G hy hz)).mpr (G.assoc _ _ _ hx hy hz).symm
  · exact fun x hx => ⟨(mult_iff G G.unit_mem hx).mpr (G.unit_law _ hx).1,
      (mult_iff G hx G.unit_mem).mpr (G.unit_law _ hx).2⟩
  · intro x y hx xy
    have e : G.inverse x = y := map_at G.unary xy
    subst y
    exact ⟨(mult_iff G (inverse_mem G hx) hx).mpr (G.inv_law _ hx).1,
      (mult_iff G hx (inverse_mem G hx)).mpr (G.inv_law _ hx).2⟩

theorem group_of_laws {A m e i : M.obj} (h : Laws M A m e i) :
    ∃ H : GroupCode M, H.carrier = A ∧ H.mul = m ∧ H.id = e ∧ H.inv = i := by
  obtain ⟨he,⟨P,p,b⟩,inv,assoc,unit,dual⟩ := h
  have act (x y) (hx : M.mem x A) (hy : M.mem y A) :
      M.mem (M.productAt m x y) A ∧ Mult M m x y (M.productAt m x y) := by
    have r := b.2 _ ((p _).mpr ⟨_,_,hx,hy,rfl⟩)
    exact ⟨r.1,_,rfl,r.2⟩
  have value {x y z} (a : Mult M m x y z) : M.productAt m x y = z := by
    obtain ⟨_,rfl,v⟩ := a
    exact map_at b v
  refine ⟨⟨A,m,e,i,he,⟨P,p,b⟩,inv,?_,?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · intro x y z hx hy hz
    obtain ⟨hu,a⟩ := act _ _ hx hy
    exact (value (assoc _ _ _ _ _ _ hx hy hz a (act _ _ hy hz).2 (act _ _ hu hz).2)).symm
  · exact fun x hx => ⟨value (unit _ hx).1,value (unit _ hx).2⟩
  · intro x hx
    have q := dual _ _ hx (inv.2 _ hx).2
    exact ⟨value q.1,value q.2⟩

def Opens (M : ZFCModel.{0}) (O A m i t : M.obj) : Prop :=
  (∀ U, M.mem U t → M.sub U A) ∧ M.mem O t ∧ M.mem A t ∧
  (∀ F, M.sub F t → ∃ U, M.mem U t ∧ ∀ x, M.mem x U ↔ ∃ V, M.mem V F ∧ M.mem x V) ∧
  (∀ U V W, M.mem U t → M.mem V t → (∀ z, M.mem z W ↔ M.mem z U ∧ M.mem z V) → M.mem W t) ∧
  (∀ x y z U, M.mem x A → M.mem y A → Mult M m x y z → M.mem U t → M.mem z U →
    ∃ V W, M.mem V t ∧ M.mem W t ∧ M.mem x V ∧ M.mem y W ∧
      ∀ a b c, M.mem a V → M.mem b W → Mult M m a b c → M.mem c U) ∧
  ∀ x y U, M.mem x A → M.atPair i x y → M.mem U t → M.mem y U →
    ∃ V, M.mem V t ∧ M.mem x V ∧ ∀ a b, M.mem a V → M.atPair i a b → M.mem b U

theorem dOpens (M : ZFCModel.{0}) (O A m i t : Nat) :
    M.D (fun s => Opens M (s O) (s A) (s m) (s i) (s t)) := by
  unfold Opens Mult
  sets16410

theorem opens_iff : Opens M M.empty G.carrier G.mul G.inv t ↔ GroupTopology G t := by
  constructor
  · rintro ⟨sub,empty,all,un,inter,mul,inv⟩
    refine ⟨sub,empty,all,?_,inter,?_,?_⟩
    · intro F h
      obtain ⟨U,hu,c⟩ := un F h
      have e := M.laws.ext U (M.sUnion F) fun x => (c x).trans (M.laws.union_spec _ _).symm
      exact e ▸ hu
    · intro x y hx hy U hu hit
      obtain ⟨V,W,hv,hw,xv,yw,r⟩ := mul _ _ _ _ hx hy ((mult_iff G hx hy).mpr rfl) hu hit
      exact ⟨V,W,hv,hw,xv,yw,fun a b av bw => r _ _ _ av bw
        ((mult_iff G (sub _ hv _ av) (sub _ hw _ bw)).mpr rfl)⟩
    · intro x hx U hu hit
      obtain ⟨V,hv,xv,r⟩ := inv _ _ _ hx (G.unary.2 _ hx).2 hu hit
      exact ⟨V,hv,xv,fun a av => r _ _ av (G.unary.2 _ (sub _ hv _ av)).2⟩
  · intro h
    refine ⟨h.subsets,h.empty,h.univ,fun F b => ⟨_,h.unions F b,fun _ =>
      M.laws.union_spec _ _⟩,h.inter,?_,?_⟩
    · intro x y z U hx hy p hu hit
      obtain rfl := (mult_iff G hx hy).mp p
      obtain ⟨V,W,hv,hw,xv,yw,r⟩ := h.mul _ _ hx hy _ hu hit
      refine ⟨V,W,hv,hw,xv,yw,fun a b c av bw e => ?_⟩
      exact (mult_iff G (h.subsets _ hv _ av) (h.subsets _ hw _ bw)).mp e ▸ r _ _ av bw
    · intro x y U hx p hu hit
      have e : G.inverse x = y := map_at G.unary p
      obtain ⟨V,hv,xv,r⟩ := h.inv _ hx _ hu (e.symm ▸ hit)
      exact ⟨V,hv,xv,fun a b av ab => (show G.inverse a = b from map_at G.unary ab) ▸ r _ av⟩

end IU1796.Ground
