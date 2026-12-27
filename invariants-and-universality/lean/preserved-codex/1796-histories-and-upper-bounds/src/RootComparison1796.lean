import CrossExponents1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q T U : M.obj} {a b c r s w : Radius M}

/-- Compare two root tests by raising to the common denominator.
    The change of direction at the unit base matters for the lower bracket. -/
theorem Tables.root_compare (e : Tables M Q T U) (l : b.le c) :
    ((unitRadius M).le a → RootTest M U a c w → RootTest M U a b w) ∧
    (a.le (unitRadius M) → RootTest M U a b w → RootTest M U a c w) := by
  obtain ⟨x,p⟩ := e.value a b.numNat
  obtain ⟨y,q⟩ := e.value a c.numNat
  obtain ⟨v,t⟩ := e.value w b.denNat
  obtain ⟨z,u⟩ := e.value w c.denNat
  obtain ⟨X,i⟩ := e.value x c.denNat
  obtain ⟨Y,j⟩ := e.value y b.denNat
  obtain ⟨V,k⟩ := e.value v c.denNat
  obtain ⟨Z,m⟩ := e.value z b.denNat
  have h := e.cross b.numNat c.denNat c.numNat b.denNat p q i j
    (fun _ _ f g => cross_bound l f g)
  have d := e.commute b.denNat c.denNat t u k m
  subst Z
  constructor
  · rintro a' ⟨r',s',o',d',g⟩
    have y' := same_radius (o'.symm.trans q)
    have z' := same_radius (d'.symm.trans u)
    subst r' s'
    exact ⟨x,v,p,t,e.reflect c.denNat i k
      ((e.rise g b.denNat b.denPos j m).left (h.1 a'))⟩
  · rintro a' ⟨r',s',o',d',g⟩
    have x' := same_radius (o'.symm.trans p)
    have v' := same_radius (d'.symm.trans t)
    subst r' s'
    exact ⟨y,z,q,u,e.reflect b.denNat j m
      ((e.rise g c.denNat c.denPos i k).left (h.2 a'))⟩

theorem Tables.shrink_bracket (e : Tables M Q T U) (j : s.le b) (k : c.le s)
    (h : RootTest M U a b w) (g : RootTest M U a c w) : RootTest M U a s w := by
  rcases radius_le_total (unitRadius M) a with p|p
  · exact (e.root_compare j).1 p h
  · exact (e.root_compare k).2 p g

end IU1796.History
