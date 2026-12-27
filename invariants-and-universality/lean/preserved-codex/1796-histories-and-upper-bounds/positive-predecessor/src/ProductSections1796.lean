import PositiveProducer1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

/-- The family may be the full roster or an internal subfamily. -/
def Family (M : ZFCModel.{0}) (k Q Z : M.obj) :=
  ∀ z, M.mem z Z → ∃ H : GroupCode M, ∃ d s, z = diagram H d ∧ Guest H k Q d s

variable {Q Z X d : M.obj}

theorem subfamily {T Y : M.obj} (r : Roster M k Q Z T) (h : M.sub Y Z) : Family M k Q Y := by
  intro z hz
  obtain ⟨H,d,e,g⟩ := (r.2 z _).mpr ⟨h _ hz,rfl⟩
  exact ⟨H,d,_,e,g⟩

theorem factor (L : Family M k Q Z) (h : M.mem (diagram G d) Z) :
    ∃ t, Guest G k Q d t := by
  obtain ⟨H,r,s,e,g⟩ := L _ h
  obtain ⟨rfl,rfl⟩ := same_diagram G e
  exact ⟨s,g⟩

theorem choose_rows {r : M.obj} {P : M.obj → M.obj → Prop}
    (L : Family M k Q Z) (c : M.Rel Z k r P)
    (ok : ∀ (H : GroupCode M) d s, M.mem (diagram H d) Z → Guest H k Q d s →
      ∃ x, M.mem x H.carrier ∧ P (diagram H d) x) :
    ∃ f, M.Map f Z k ∧ ∀ z, M.mem z Z → P z (M.app f z) := by
  apply ZFCModel.select c
  intro z hz
  obtain ⟨H,d,s,rfl,g⟩ := L _ hz
  obtain ⟨x,hx,p⟩ := ok H d s hz g
  exact ⟨x,g.subset _ hx,p⟩

def Point (M : ZFCModel.{0}) (z x : M.obj) :=
  ∃ A m e i d, Components M z A m e i d ∧ M.mem x A

def Default (M : ZFCModel.{0}) (z x : M.obj) :=
  ∃ A m e i d, Components M z A m e i d ∧ x = e

theorem point_iff {x : M.obj} : Point M (diagram G d) x ↔ M.mem x G.carrier := by
  constructor
  · rintro ⟨_,_,_,_,_,c,h⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_inj (components_iff.mp c)
    exact h
  · exact fun h => ⟨G.carrier,G.mul,G.id,G.inv,d,components_iff.mpr rfl,h⟩

theorem default_iff {x : M.obj} : Default M (diagram G d) x ↔ x = G.id := by
  constructor
  · rintro ⟨_,_,_,_,_,c,h⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_inj (components_iff.mp c)
    exact h
  · exact fun h => ⟨G.carrier,G.mul,G.id,G.inv,d,components_iff.mpr rfl,h⟩

def Section (M : ZFCModel.{0}) (k Z f : M.obj) :=
  M.Map f Z k ∧
    (∀ (H : GroupCode M) d, M.mem (diagram H d) Z → M.mem (M.app f (diagram H d)) H.carrier) ∧
    ∃ S, FiniteSet M S ∧ ∀ (H : GroupCode M) d, M.mem (diagram H d) Z →
      ¬M.mem (diagram H d) S → M.app f (diagram H d) = H.id

def Sections (M : ZFCModel.{0}) (k Z X : M.obj) := ∀ f, M.mem f X ↔ Section M k Z f

theorem sections (L : Family M k Q Z) : ∃ X, Sections M k Z X := by
  obtain ⟨A,a⟩ := M.map_space Z k
  obtain ⟨X,b⟩ := M.cut A (M.env M.omega)
    (fun v => (∀ z x, M.atPair (v 0) z x → Point M z x) ∧ ∃ S n, M.mem n (v 1) ∧
      M.Equinum S n ∧ ∀ z x, M.atPair (v 0) z x → ¬M.mem z S → Default M z x)
    (by unfold Point Default Components; sets16410)
  refine ⟨X,fun f => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨fa,r,S,n,hn,e,u⟩ := (b _).mp h
    have m := (a _).mp fa
    exact ⟨m,fun H d hz => (point_iff H).mp (r _ _ (m.2 _ hz).2),
      S,⟨n,hn,e⟩,fun H d hz no => (default_iff H).mp (u _ _ (m.2 _ hz).2 no)⟩
  · rintro ⟨m,r,S,⟨n,hn,e⟩,u⟩
    refine (b _).mpr ⟨(a _).mpr m,?_,S,n,hn,e,?_⟩
    · intro z x p
      change M.atPair f z x at p
      have hz := (pair_domain m p).1
      obtain ⟨H,d,s,rfl,_⟩ := L _ hz
      rw [← map_at m p]
      exact (point_iff H).mpr (r _ _ hz)
    · intro z x p no
      change M.atPair f z x at p
      have hz := (pair_domain m p).1
      obtain ⟨H,d,s,rfl,_⟩ := L _ hz
      rw [← map_at m p]
      exact (default_iff H).mpr (u _ _ hz no)

theorem section_ext {f g : M.obj} (L : Family M k Q Z) (s : Sections M k Z X)
    (hf : M.mem f X) (hg : M.mem g X)
    (eq : ∀ (H : GroupCode M) d, M.mem (diagram H d) Z →
      M.app f (diagram H d) = M.app g (diagram H d)) : f = g := by
  apply M.map_ext ((s _).mp hf).1 ((s _).mp hg).1
  intro z hz
  obtain ⟨H,d,t,rfl,_⟩ := L _ hz
  exact eq _ _ hz

theorem empty_finite (M : ZFCModel.{0}) : FiniteSet M M.empty :=
  ⟨_,M.laws.infinity.1.1,antisymm (M.refl_bound _) (M.refl_bound _)⟩

theorem neutral_section (L : Family M k Q Z) (s : Sections M k Z X) :
    ∃ e, M.mem e X ∧ ∀ (H : GroupCode M) d, M.mem (diagram H d) Z →
      M.app e (diagram H d) = H.id := by
  obtain ⟨r,c⟩ := M.relate Z k (M.env Z)
    (fun v => Default M (v 0) (v 1)) (by unfold Default Components; sets16410)
  obtain ⟨e,m,h⟩ := choose_rows L c (fun H d _ _ _ =>
    ⟨_,H.unit_mem,(default_iff H (d := d)).mpr rfl⟩)
  have u (H : GroupCode M) d (hz : M.mem (diagram H d) Z) :
      M.app e (diagram H d) = H.id := (default_iff H).mp (h _ hz)
  exact ⟨e,(s _).mpr ⟨m,fun H d hz => (u H d hz).symm ▸ H.unit_mem,
    _,empty_finite M,fun H d hz _ => u H d hz⟩,u⟩

end IU1796.Ground
