import AddedFaces1794

/-! Ground sections of the projection relation assemble into its entire tagged incidence set by finite union. -/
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

def Coordinates.sectionAt (c : Coordinates X) (i : I) : Obj.{u} :=
  .mk (Tuple X) fun x => tag3 (c.site x) (Raw.label i) (c.face (tag X x i))

theorem Ground.positions [Finite I] (d : Ground V) (ho : omegaCode ∈ V) :
    keys I ∈ V := by
  have m : ∀ i : I, Raw.label i ∈ V := by
    intro i
    apply d.trans ho
    unfold Raw.label
    have b : (#I).ord < (ℵ₀ : Cardinal.{u+1}).ord := ord_lt_ord.mpr mk_lt_aleph0
    exact (ordinal_domain _).trans ((ordinal_member _ _).mpr ⟨_,b,.refl _⟩)
      ((ordinal_enum _).inside _)
  obtain ⟨_,hs,u⟩ := d.finite_graph ho I Raw.label m
  exact (PSet.Mem.congr_left (PSet.Mem.ext fun z => ((keys_enum I).all z).trans (u z).symm)).mpr hs

theorem Ground.edge_union [Finite I] (d : Ground V) (h : l₀.nodes ∈ V)
    (all : ∀ i, l₀.sectionAt i ∈ V) : l₀.edges ∈ V := by
  obtain ⟨_,ha,r⟩ := d.finite_graph h I l₀.sectionAt all
  obtain ⟨_,hb,m⟩ := d.union ha
  apply (PSet.Mem.congr_left ?_).mpr hb
  apply PSet.Mem.ext
  intro z
  rw [m]
  constructor
  · intro t
    obtain ⟨⟨x,i⟩,e⟩ := PSet.mem_def.mp t
    exact ⟨_,(r _).mpr ⟨i,.refl _⟩,PSet.mem_def.mpr ⟨x,e⟩⟩
  · rintro ⟨_,hy,t⟩
    obtain ⟨i,e⟩ := (r _).mp hy
    obtain ⟨x,u⟩ := PSet.mem_def.mp ((PSet.Mem.congr_right e).mp t)
    exact PSet.mem_def.mpr ⟨(x,i),u⟩

theorem Ground.one_section (d : Ground V) (hi : keys I ∈ V)
    (hs : l₀.nodes ∈ V) (ht : l₀.ports ∈ V) (i : I)
    (f : Obj.{u} → Obj.{u} → Prop) (fm : Binary V f)
    (eq : ∀ x : Tuple X, ∀ y ∈ l₀.ports, f (l₀.site x) y ↔ y.Equiv (l₀.face (tag X x i)))
    (ext : Compatible f) : l₀.sectionAt i ∈ V := by
  obtain ⟨F,hf,p,m⟩ := d.relation hs ht f fm ext
  have iv := d.trans hi ((keys_enum _).inside i)
  obtain ⟨_,hp,r⟩ := d.product hs hi
  obtain ⟨_,hd,t⟩ := d.product hp ht
  have b : Formula V (fun z : Obj.{u} => ∃ u ∈ l₀.nodes, ∃ y ∈ l₀.ports,
      z.Equiv (tag3 u (Raw.label i) y) ∧ pairSet u y ∈ F) := by
    unfold tag3;ground_formula
  obtain ⟨_,ha,a⟩ := d.sep hd _ b
  apply (PSet.Mem.congr_left ?_).mpr ha
  apply PSet.Mem.ext
  intro z
  rw [a]
  constructor
  · intro h
    obtain ⟨x,e⟩ := PSet.mem_def.mp h
    have hx := l₀.node.inside x
    have hy := l₀.port.inside (tag X x i)
    exact ⟨(t _).mpr ⟨_,(r _).mpr ⟨_,hx,_,(keys_enum _).inside i,.refl _⟩,_,hy,e⟩,
      _,hx,_,hy,e,(m _ hx _ hy).mpr ((eq _ _ hy).mpr (.refl _))⟩
  · rintro ⟨_,_,hx,_,hy,e,u⟩
    obtain ⟨x,ex⟩ := (l₀.node.all _).mp hx
    have ey := (eq x _ hy).mp (ext ex (.refl _) ((m _ hx _ hy).mp u))
    exact PSet.mem_def.mpr ⟨x,e.trans (pairSet_congr (pairSet_congr ex (.refl _)) ey)⟩

end IU1794.Extension.Internal.Ordinary.Total
end
