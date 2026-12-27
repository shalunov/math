import ScaleAddition1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R T U p f P V x y L H : M.obj}

/-- A rational obstruction. There is a fixed gap i < j. At every dilation t > 1,
    some rational base passing the two root tests below i fails all brackets
    below j after dilation. No filters, lengths, or ambient reals occur. -/
def DilationGap (M : ZFCModel.{0}) (U p : M.obj) :=
  ∃ i j, Strict i j ∧ ∀ t, Strict (unitRadius M) t →
    ∃ a b c r v, M.mem (frac b) p ∧ ¬M.mem (frac c) p ∧
      RootTest M U a b r ∧ RootTest M U a c r ∧ Strict r i ∧ Times t a v ∧
      ¬∃ b' c' s, M.mem (frac b') p ∧ ¬M.mem (frac c') p ∧
        RootTest M U v b' s ∧ RootTest M U v c' s ∧ Strict s j

theorem Exponent.limit_or_gap (e : Exponent M Q R T U p f P) (u : MaxFIP M X V)
    (m : M.Map L X R) (h : CutLimit M V L x) (hx : M.mem x R)
    (val : ∀ i, M.mem i X → M.app H i = M.app P (M.app L i)) :
    CutLimit M V H (M.app P x) ∨ DilationGap M U p := by
  by_cases g : DilationGap M U p
  · exact .inr g
  left
  intro j
  constructor
  · intro v
    obtain ⟨i,k,l⟩ := ((e.line _).mp (e.map.2 _ hx).1).round _ v
    obtain ⟨B,o,d⟩ := e.high u m h hx l
    refine ⟨i,k,B,o,?_⟩
    intro Y hy
    rw [val _ (u.sub o _ hy)]
    exact d _ hy
  rintro ⟨i,k,y⟩
  apply Classical.byContradiction
  intro bad
  refine g ⟨i,j,k,?_⟩
  intro t lt
  obtain ⟨Y,z,w,d⟩ := (y.both (h.inflate e.fractions e.line u m hx lt) u).hit u
  rw [val _ z] at w
  obtain ⟨r,l,a,b,c,ha,hb,hc,p1,p2⟩ := (e.upper _ (m.2 _ z).1 i).mp w
  obtain ⟨v,s⟩ := times_exists t a
  refine ⟨a,b,c,r,v,hb,hc,p1,p2,l,s,?_⟩
  rintro ⟨b',c',j',lo,hi,u',v',l'⟩
  exact bad ((e.upper _ hx j).mpr ⟨j',l',v,b',c',d _ _ s ha,lo,hi,u',v'⟩)

end IU1796.History
