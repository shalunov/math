import CodedOmission1794

/-! Adjoin exactly one axis. Its elements are representatives of the members of the internal function set. The new site code is an ordered pair. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1632
variable {I : Type (u+1)} {X : I → Type (u+1)} {s₀ : Spaces.{u}}
variable {l₀ : Coordinates X}

def NextAxis (X : I → Type (u+1)) (Y : Obj.{u}) : Option I → Type (u+1)
  | none => Point Y Y
  | some i => X i

def front (x : Tuple (NextAxis X Y)) : Tuple X := fun i => x (some i)

def append (x : Tuple X) (y : Point Y Y) : Tuple (NextAxis X Y)
  | none => y
  | some i => x i

def addedFace (c : Coordinates X) (Y a b : Obj.{u}) : TaggedFace (NextAxis X Y) → Obj.{u}
  | ⟨none,t⟩ => pairSet a (c.site fun i => t ⟨some i,by simp⟩)
  | ⟨some i,t⟩ =>
    pairSet b (pairSet (c.face ⟨i,fun j => t ⟨some j.val,by simp [j.property]⟩⟩)
      (repr (C := Y) (R := Y) (t ⟨none,by simp⟩)))

theorem added_inj (c : Coordinates X) (ne : ¬a.Equiv b) (Y : Obj.{u})
    (v w : TaggedFace (NextAxis X Y))
    (h : (addedFace c Y a b v).Equiv (addedFace c Y a b w)) : v = w := by
  rcases v with ⟨_|i,t⟩ <;> rcases w with ⟨_|j,u⟩
  · have eq := c.node.inj _ _ (groundPair_inj h).2
    apply congrArg (Sigma.mk none)
    funext z
    rcases z with ⟨_|z,hz⟩
    · exact (hz rfl).elim
    · exact congrFun eq z
  · exact (ne (groundPair_inj h).1).elim
  · exact (ne (groundPair_inj h).1.symm).elim
  · obtain ⟨ef,ev⟩ := groundPair_inj (groundPair_inj h).2
    obtain ⟨e₁,e₂⟩ := Sigma.mk.inj (c.port.inj _ _ ef)
    subst j
    have eq := eq_of_heq e₂
    apply congrArg (Sigma.mk (some i))
    funext z
    rcases z with ⟨_|z,hz⟩
    · exact repr_inj ev
    · exact congrFun eq ⟨z,fun h => hz (congrArg some h)⟩

def extendCodes (c : Coordinates X) (Y : Obj.{u}) (ne : ¬a.Equiv b) :
    Coordinates (NextAxis X Y) where
  site x := pairSet (c.site (front x)) (repr (C := Y) (R := Y) (x none))
  face := addedFace c Y a b
  nodes := .mk (Tuple (NextAxis X Y)) fun x =>
    pairSet (c.site (front x)) (repr (C := Y) (R := Y) (x none))
  ports := .mk (TaggedFace (NextAxis X Y)) (addedFace c Y a b)
  node := by
    refine ⟨fun _ => PSet.mem_def,fun x y h => ?_⟩
    obtain ⟨u,v⟩ := groundPair_inj h
    have ef := c.node.inj _ _ u
    funext z
    cases z with
    | none => exact repr_inj v
    | some i => exact congrFun ef i
  port := ⟨fun _ => PSet.mem_def,added_inj c ne Y⟩

theorem extend_cart (c : Coordinates X) (Y : Obj.{u}) (ne : ¬a.Equiv b) :
    Cartesian c.nodes Y (extendCodes c Y ne).nodes := by
  intro z
  rw [(extendCodes c Y ne).node.all]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,c.node.inside (front x),_,repr_mem (C := Y) (R := Y) (x none),h⟩
  · rintro ⟨_,hx,_,hy,e⟩
    obtain ⟨x,ex⟩ := (c.node.all _).mp hx
    obtain ⟨y,ey⟩ := repr_all Y hy
    exact ⟨append x y,e.trans (pairSet_congr ex ey)⟩

end IU1794.Extension.Internal.Ordinary.Total
end
