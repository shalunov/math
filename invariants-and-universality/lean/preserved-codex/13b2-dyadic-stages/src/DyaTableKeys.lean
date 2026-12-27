import DyaDecisions
/-! Keys use the actual Bank13B2.Prefix representation. Coordinate zero
is a raw member of the presented first carrier. Coordinate one is a checked name. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}



variable {r p y a X R : V.obj}

def slot (V : ZFCModel.{0}) (p : V.obj) := V.singleton (V.ordered V.empty p)

theorem slot_iff (V : ZFCModel.{0}) (p z : V.obj) :
    V.mem z (slot V p) ↔ z = V.ordered V.empty p :=
  (V.laws.pair_spec _ _ _).trans ⟨fun h => h.elim id id,Or.inl⟩

theorem slot_inj {q : V.obj} (e : slot V p = slot V q) : p = q := by
  have h := (slot_iff V p _).mpr rfl
  rw [e] at h
  exact (ordered_inj (M := V) ((slot_iff _ _ _).mp h)).2

theorem slot_prefix (V : ZFCModel.{0}) (p : V.obj) : Prefix V (slot V p) V.one (slot V p) := by
  intro z
  exact ⟨fun h => ⟨h,_,_,(slot_iff V p _).mp h,(V.mem_succ _ _).mpr (.inr rfl)⟩,And.left⟩

theorem prefix_eq {b : V.obj} (h : Prefix V r a b) (e : Prefix V r a p) : b = p :=
  V.laws.ext _ _ (fun z => (h z).trans (e z).symm)

def Records (V : ZFCModel.{0}) (Y R T : V.obj) :=
  ∀ q z, V.atPair T q z ↔ ∃ p y, Valid V p ∧ V.mem y Y ∧ V.atPair R p y ∧
    q = slot V p ∧ z = V.ordered V.one y

theorem record_exists (V : ZFCModel.{0}) (Y R : V.obj) : ∃ T, Records V Y R T := by
  obtain ⟨U,u⟩ := V.cartesian V.one (pres V).carrier
  obtain ⟨W,w⟩ := V.cartesian (V.singleton V.one) Y
  obtain ⟨T,t⟩ := V.relate (V.power U) W (push R (push V.empty (V.env V.one)))
    (fun s => ∃ p y, V.atPair (s 2) p y ∧ (∀ e, V.mem e (s 0) ↔ e = V.ordered (s 3) p) ∧
      s 1 = V.ordered (s 4) y) (by int16410)
  change V.Rel (V.power U) W T (fun q z => ∃ p y, V.atPair R p y ∧
    (∀ e, V.mem e q ↔ e = V.ordered V.empty p) ∧ z = V.ordered V.one y) at t
  refine ⟨T,?_⟩
  intro q z
  constructor
  · intro h
    obtain ⟨b,c,l,k,d⟩ := t.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) d
    obtain ⟨p,y,g,f,rfl⟩ := (t.2 _ _ l k).mp h
    have b := (V.laws.power_spec _ _).mp l _ ((f _).mpr rfl)
    exact ⟨p,y,((pres V).valid _).mp ((product_entry u _ _).mp b).2,
      ((product_entry w _ _).mp k).2,g,V.laws.ext _ _ fun e => (f e).trans (slot_iff _ _ _).symm,rfl⟩
  · rintro ⟨p,y,hp,hy,h,rfl,rfl⟩
    have l : V.mem (slot V p) (V.power U) := by
      apply (V.laws.power_spec _ _).mpr
      intro z hz
      rw [(slot_iff _ _ _).mp hz]
      exact (product_entry u _ _).mpr ⟨(V.mem_succ _ _).mpr (.inr rfl),((pres V).valid _).mpr hp⟩
    exact (t.2 _ _ l ((product_entry w _ _).mpr
      ⟨(V.laws.pair_spec _ _ _).mpr (.inl rfl),hy⟩)).mpr ⟨_,_,h,slot_iff _ _,rfl⟩

theorem record_iff {T : V.obj} (h : Records V X R T) (hp : Valid V p) (hy : V.mem y X) :
    V.atPair T (slot V p) (V.ordered V.one y) ↔ V.atPair R p y := by
  constructor
  · intro e
    obtain ⟨u,v,_,_,m,d,w⟩ := (h _ _).mp e
    obtain rfl := slot_inj d
    obtain rfl := (ordered_inj (M := V) w).2
    exact m
  · exact fun m => (h _ _).mpr ⟨_,_,hp,hy,m,rfl,rfl⟩

theorem allows_iff {T : V.obj} (h : Prefix V r V.one (slot V p)) :
    allows V T r V.one y ↔ V.atPair T (slot V p) (V.ordered V.one y) := by
  constructor
  · rintro ⟨u,_,b,rfl,k⟩
    exact prefix_eq b h ▸ k
  · exact fun k => ⟨_,_,h,rfl,k⟩

theorem extends_iff {D : V.obj} (h : Prefix V r V.one (slot V p)) :
    extendsAt V D r V.one y a ↔ y = a ∨ V.atPair D (slot V p) (V.ordered V.one (V.ordered y a)) := by
  refine or_congr Iff.rfl ⟨?_,fun k => ⟨_,h,k⟩⟩
  rintro ⟨u,b,k⟩
  exact prefix_eq b h ▸ k

end IU13B2.Dyadic
