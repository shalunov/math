import DyaInterpolate

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}



variable {i k u v a b t L j m f H : V.obj}

theorem tag_injective (e : tag V i k u v = tag V j m a b) :
    i = j ∧ k = m ∧ u = a ∧ v = b := by
  obtain ⟨p,q⟩ := ordered_inj (M := V) e
  obtain ⟨r,s⟩ := ordered_inj (M := V) q
  exact ⟨p,r,ordered_inj (M := V) s⟩

theorem dTag (V : ZFCModel.{0}) (z i k u v : Nat) :
    V.D (fun a => a z = tag V (a i) (a k) (a u) (a v)) := by
  have h : V.D (fun a => ∃ r t, r = V.ordered (a u) (a v) ∧ t = V.ordered (a k) r ∧
      a z = V.ordered (a i) t) := by int16410
  exact h.congr fun _ => ⟨fun ⟨_,_,rfl,rfl,h⟩ => h,fun e => ⟨_,_,rfl,rfl,e⟩⟩

theorem bits_in {x : V.obj} (h : V.mem x (V.power k)) (o : V.mem k V.omega) : V.mem x (C V) :=
  (V.laws.power_spec _ _).mpr (fun _ e => V.omega_ord.1 _ o _ ((V.laws.power_spec _ _).mp h _ e))

theorem layer (A : Stock V) (hi : V.mem i V.omega) (hk : V.mem k V.omega)
    (r : V.Map t (V.power k) (V.power i)) :
    ∃ L, V.mem L A.stems ∧ ∀ j m a b, Row V L j m a b ↔ j = i ∧ m = k ∧ V.atPair t a b := by
  obtain ⟨B,d⟩ := V.cut A.tags (push i (push k (V.env t)))
    (fun s => ∃ x y, s 0 = tag V (s 1) (s 2) x y ∧ V.atPair (s 3) x y)
    (by repeat first | apply dTag | apply D.atPair | apply D.both | apply D.some)
  change ∀ z, V.mem z B ↔ V.mem z A.tags ∧ ∃ x y, z = tag V i k x y ∧ V.atPair t x y at d
  refine ⟨B,(A.stemsets _).mpr ⟨fun _ e => ((d _).mp e).1,?_⟩,?_⟩
  · obtain ⟨R,w⟩ := V.relate (V.power k) B (push i (push k (V.env t)))
      (fun s => ∃ y, s 1 = tag V (s 2) (s 3) (s 0) y ∧ V.atPair (s 4) (s 0) y)
      (by repeat first | apply dTag | apply D.atPair | apply D.both | apply D.some)
    change V.Rel (V.power k) B R (fun x z => ∃ y, z = tag V i k x y ∧ V.atPair t x y) at w
    apply finite_cover (R := R) (finite_digits hk)
    · intro z hz
      obtain ⟨_,x,y,h,p⟩ := (d _).mp hz
      have a := (pair_domain r p).1
      exact ⟨_,a,(w.2 _ _ a hz).mpr ⟨y,h,p⟩⟩
    intro x hx U hU
    apply one_fiber
    intro z l hz hl
    obtain ⟨u,p⟩ := (hU _).mp hz
    obtain ⟨v,q⟩ := (hU _).mp hl
    obtain ⟨a,rfl,e⟩ := (w.2 _ _ hx u).mp p
    obtain ⟨b,rfl,g⟩ := (w.2 _ _ hx v).mp q
    rw [← map_at r e,← map_at r g]
  · intro j m a b
    constructor
    · intro h
      obtain ⟨_,x,y,e,p⟩ := (d _).mp h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := tag_injective e
      exact ⟨rfl,rfl,p⟩
    · rintro ⟨rfl,rfl,p⟩
      obtain ⟨x,y⟩ := pair_domain r p
      exact (d _).mpr ⟨(A.table _).mpr ⟨_,_,_,_,hi,hk,bits_in x hk,bits_in y hi,rfl⟩,_,_,rfl,p⟩

theorem layer_term (hi : V.mem i V.omega) (hk : V.mem k V.omega)
    (r : V.Map t (V.power k) (V.power i))
    (force : ∀ a, V.sub a k → Gives V H f i k a (V.app t a))
    (least : ∀ j, V.mem j k → ¬ Fits V H f i j)
    (rows : ∀ m a b, V.mem m V.omega → V.mem a (C V) → V.mem b (C V) →
      (Row V L i m a b ↔ m = k ∧ V.atPair t a b)) :
    Term V V.omega (C V) L i k := by
  refine ⟨?_,?_,?_⟩
  · intro m hm x hx y hy e
    obtain ⟨u,p⟩ := (rows _ _ _ hm hx hy).mp e
    obtain ⟨a,b⟩ := pair_domain r p
    exact ⟨u,(V.laws.power_spec _ _).mp a,(V.laws.power_spec _ _).mp b⟩
  · intro x hx sub
    obtain ⟨a,b⟩ := r.2 _ ((V.laws.power_spec _ _).mpr sub)
    have y := bits_in a hi
    exact ⟨_,y,(rows _ _ _ hk hx y).mpr ⟨rfl,b⟩,
      fun _ u p => (map_at r ((rows _ _ _ hk hx u).mp p).2).symm⟩
  · intro j hj
    apply Classical.byContradiction
    intro no
    apply least _ hj
    intro x y a b hx hy p q eq
    obtain ⟨u,hu,s,e⟩ := restrict_real V x k hk
    obtain ⟨v,hv,d,w⟩ := restrict_real V y k hk
    obtain ⟨c,l⟩ := r.2 _ ((V.laws.power_spec _ _).mpr s)
    obtain ⟨g,z⟩ := r.2 _ ((V.laws.power_spec _ _).mpr d)
    have m : MatchesWord V u v j := fun n hn => by
      have h := V.omega_ord.2.1 _ hk _ hj _ hn
      exact ((e n h).symm.trans (eq _ hn)).trans (w n h)
    have en : V.app t u = V.app t v := Classical.byContradiction fun ne =>
      no ⟨u,hu,_,bits_in c hi,v,hv,_,bits_in g hi,
        (rows _ _ _ hk hu (bits_in c hi)).mpr ⟨rfl,l⟩,
        (rows _ _ _ hk hv (bits_in g hi)).mpr ⟨rfl,z⟩,m,ne⟩
    have h := force _ s _ _ hx p e
    rw [en] at h
    exact fun n hn => (h _ hn).trans (force _ d _ _ hy q w _ hn).symm

end IU13B2.Dyadic
