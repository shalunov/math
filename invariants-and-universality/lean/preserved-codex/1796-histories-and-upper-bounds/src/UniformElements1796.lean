import FrameAlgebra1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G : GroupCode M) {W U A Q d x y z : M.obj}

/-- A uniform modulus on an ultrafilter-large set for each target radius.
    The witnesses may vary with the radius. -/
def RegularAt (d U : M.obj) (a : M.obj → M.obj) :=
  ∀ q : Radius M, ∃ b : Radius M, Large M U (fun Y => Controls G d (a Y) q b)

def BiRegular (d U x : M.obj) :=
  RegularAt G d U (M.app x) ∧ RegularAt G d U (fun Y => G.inverse (M.app x Y))

def CodeRegular (M : ZFCModel.{0}) (X e m i d Q U x : M.obj) :=
  ∀ q, M.mem q Q → ∃ b c D, M.mem b Q ∧ M.mem c Q ∧ M.mem D U ∧
    ∀ Y a v, M.mem Y D → M.atPair x Y a → M.atPair i a v →
      Control M X e m i d a q b ∧ Control M X e m i d v q c

theorem regular_iff (u : MaxFIP M W U) (q : Fractions M Q) (m : M.Map x W G.carrier) :
    CodeRegular M G.carrier G.id G.mul G.inv d Q U x ↔ BiRegular G d U x := by
  constructor
  · intro h
    have get (r : Radius M) : ∃ b c : Radius M, Large M U (fun Y =>
        Controls G d (M.app x Y) r b ∧ Controls G d (G.inverse (M.app x Y)) r c) := by
      obtain ⟨i,j,D,hi,hj,d',p⟩ := h _ (q.has r)
      obtain ⟨b,rfl⟩ := (q _).mp hi
      obtain ⟨c,rfl⟩ := (q _).mp hj
      refine ⟨b,c,D,d',?_⟩
      intro Y hy
      have a := m.2 _ (u.sub d' _ hy)
      have e := p _ _ _ hy a.2 (G.unary.2 _ a.1).2
      exact ⟨(control_iff G a.1 r b).mp e.1,(control_iff G (inverse_mem G a.1) r c).mp e.2⟩
    constructor
    · intro r
      obtain ⟨b,_,v⟩ := get r
      exact ⟨b,v.mono (fun _ h => h.1)⟩
    · intro r
      obtain ⟨_,c,v⟩ := get r
      exact ⟨c,v.mono (fun _ h => h.2)⟩
  · intro h a ha
    obtain ⟨r,rfl⟩ := (q _).mp ha
    obtain ⟨b,l⟩ := h.1 r
    obtain ⟨c,t⟩ := h.2 r
    obtain ⟨D,hD,j⟩ := l.both t u
    refine ⟨_,_,D,q.has b,q.has c,hD,?_⟩
    intro Y z v hy p e
    have hx := (m.2 _ (u.sub hD _ hy)).1
    have s := j _ hy
    rw [← map_at m p] at e
    rw [← map_at m p,← map_at G.unary e]
    exact ⟨(control_iff G hx r b).mpr s.1,(control_iff G (inverse_mem G hx) r c).mpr s.2⟩

theorem assoc {a b c : M.obj} (ha : M.mem a G.carrier) (hb : M.mem b G.carrier)
    (hc : M.mem c G.carrier) : G.prod (G.prod a b) c = G.prod a (G.prod b c) :=
  G.assoc _ _ _ ha hb hc

theorem turn_product {a b t : M.obj} (ha : M.mem a G.carrier) (hb : M.mem b G.carrier)
    (ht : M.mem t G.carrier) : turn G (G.prod a b) t = turn G b (turn G a t) := by
  have i := inverse_mem G ha
  have j := inverse_mem G hb
  have h := product_mem G i ht
  unfold turn
  rw [inverse_product G ha hb,assoc G j i ht,
      ← assoc G (product_mem G j h) ha hb,assoc G j h ha]

theorem RegularAt.product {a b c : M.obj → M.obj}
    (p : RegularAt G d U a) (q : RegularAt G d U b) (u : MaxFIP M W U)
    (ha : ∀ Y, M.mem Y W → M.mem (a Y) G.carrier)
    (hb : ∀ Y, M.mem Y W → M.mem (b Y) G.carrier)
    (e : ∀ Y, M.mem Y W → c Y = G.prod (a Y) (b Y)) : RegularAt G d U c := by
  intro r
  obtain ⟨s,h⟩ := q r
  obtain ⟨t,n⟩ := p s
  obtain ⟨D,v,l⟩ := n.both h u
  refine ⟨t,D,v,?_⟩
  intro Y hy x hx b'
  have k := u.sub v _ hy
  have a' := l _ hy
  rw [e _ k,turn_product G (ha _ k) (hb _ k) hx]
  exact a'.2 _ (turn_mem G (ha _ k) hx) (a'.1 _ hx b')

theorem BiRegular.product (p : BiRegular G d U x) (q : BiRegular G d U y)
    (u : MaxFIP M W U) (mx : M.Map x W G.carrier) (my' : M.Map y W G.carrier)
    (e : ∀ Y, M.mem Y W → M.app z Y = G.prod (M.app x Y) (M.app y Y)) :
    BiRegular G d U z := by
  constructor
  · exact p.1.product G q.1 u (fun _ h => (mx.2 _ h).1) (fun _ h => (my'.2 _ h).1) e
  · apply q.2.product G p.2 u (fun _ h => inverse_mem G (my'.2 _ h).1)
      (fun _ h => inverse_mem G (mx.2 _ h).1)
    intro Y hy
    rw [e Y hy,inverse_product G (mx.2 _ hy).1 (my'.2 _ hy).1]

end IU1796.History
