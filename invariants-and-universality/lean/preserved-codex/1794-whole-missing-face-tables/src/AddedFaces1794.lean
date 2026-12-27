import NextAxis1794

/-! The added tagged face set is the disjoint sum of the old sites and the product of the old tagged faces with the new axis. -/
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

theorem tag_onto (x : Tuple X) (t : TaggedFace X) : ∃ y : Tuple X, ∃ i, tag X y i = t := by
  classical
  obtain ⟨i,v⟩ := t
  refine ⟨fun j => if h : j = i then x j else v ⟨j,h⟩,i,?_⟩
  apply congrArg (Sigma.mk i)
  funext j
  exact dite_eq_right j.property

theorem Coordinates.cover_port (c : Coordinates X) (x : Tuple X) (ht : t ∈ c.ports) :
    ∃ y : Tuple X, ∃ i, t.Equiv (c.face (tag X y i)) := by
  obtain ⟨f,e⟩ := (c.port.all _).mp ht
  obtain ⟨y,i,rfl⟩ := tag_onto x f
  exact ⟨_,_,e⟩

theorem extend_ports (c : Coordinates X) (x : Tuple X) (ne : ¬a.Equiv b) (Y : Obj.{u})
    (z : Obj.{u}) :
    z ∈ (extendCodes c Y ne).ports ↔
      (∃ s ∈ c.nodes, z.Equiv (pairSet a s)) ∨
      (∃ t ∈ c.ports, ∃ y ∈ Y, z.Equiv (pairSet b (pairSet t y))) := by
  rw [(extendCodes c Y ne).port.all]
  constructor
  · rintro ⟨⟨_|i,v⟩,e⟩
    · exact .inl ⟨_,c.node.inside (fun j => v ⟨some j,by simp⟩),e⟩
    · exact .inr ⟨_,c.port.inside ⟨i,fun j => v ⟨some j.val,by simp [j.property]⟩⟩,
        _,repr_mem (C := Y) (R := Y) (v ⟨none,by simp⟩),e⟩
  · rintro (⟨_,hs,e⟩|⟨_,ht,_,hy,e⟩)
    · obtain ⟨s,t⟩ := (c.node.all _).mp hs
      let v : Face (NextAxis X Y) none := fun j => match j with
        | ⟨none,h⟩ => (h rfl).elim
        | ⟨some k,_⟩ => s k
      exact ⟨⟨none,v⟩,e.trans (pairSet_congr (.refl _) t)⟩
    · obtain ⟨z,i,t⟩ := c.cover_port x ht
      obtain ⟨y,u⟩ := repr_all Y hy
      exact ⟨tag _ (append z y) (some i),e.trans
        (pairSet_congr (.refl _) (pairSet_congr t u))⟩

theorem Ground.cartesian_in (d : Ground V) (ha : a ∈ V) (hb : b ∈ V)
    (pr : Cartesian a b T) : T ∈ V := by
  obtain ⟨S,hs,m⟩ := d.product ha hb
  exact (PSet.Mem.congr_left (PSet.Mem.ext fun z => (pr z).trans (m z).symm)).mpr hs

theorem Ground.sum_pair (d : Ground V) (ha : a ∈ V) (hb : b ∈ V) :
    ∃ T ∈ V, ∀ z, z ∈ T ↔ z ∈ a ∨ z ∈ b := by
  obtain ⟨T,ht,t⟩ := d.union (d.pair ha hb)
  refine ⟨_,ht,fun z => (t _).trans ?_⟩
  constructor
  · rintro ⟨_,hy,e⟩
    exact (PSet.mem_pair.mp hy).imp (fun h => (PSet.Mem.congr_right h).mp e)
      (fun h => (PSet.Mem.congr_right h).mp e)
  · exact Or.rec (fun h => ⟨_,PSet.mem_pair.mpr (.inl (.refl _)),h⟩)
      (fun h => ⟨_,PSet.mem_pair.mpr (.inr (.refl _)),h⟩)

theorem Ground.tagged (d : Ground V) (ha : a ∈ V) (hb : b ∈ V) :
    ∃ T ∈ V, ∀ z, z ∈ T ↔ ∃ x ∈ b, z.Equiv (pairSet a x) := by
  obtain ⟨_,ht,h⟩ := d.product (d.single ha) hb
  refine ⟨_,ht,fun _ => (h _).trans ?_⟩
  exact ⟨fun ⟨_,hu,_,hx,e⟩ => ⟨_,hx,e.trans (pairSet_congr (PSet.mem_singleton.mp hu) (.refl _))⟩,
    fun ⟨_,hx,e⟩ => ⟨_,PSet.mem_singleton.mpr (.refl _),_,hx,e⟩⟩

theorem Ground.ports_in (d : Ground V) (x : Tuple X) (ne : ¬a.Equiv b)
    (ha : a ∈ V) (hb : b ∈ V) (hs : l₀.nodes ∈ V) (ht : l₀.ports ∈ V) (hy : Y ∈ V) :
    (extendCodes l₀ Y ne).ports ∈ V := by
  obtain ⟨_,hw,pr⟩ := d.product ht hy
  obtain ⟨_,hu,u⟩ := d.tagged ha hs
  obtain ⟨_,hv,v⟩ := d.tagged hb hw
  obtain ⟨_,hz,m⟩ := d.sum_pair hu hv
  apply (PSet.Mem.congr_left ?_).mpr hz
  apply PSet.Mem.ext
  intro z
  rw [extend_ports _ x,m,u,v]
  apply or_congr_right
  constructor
  · rintro ⟨_,ht,_,hy,e⟩
    exact ⟨_,(pr _).mpr ⟨_,ht,_,hy,.refl _⟩,e⟩
  · rintro ⟨_,h,e⟩
    obtain ⟨_,ht,_,hy,t⟩ := (pr _).mp h
    exact ⟨_,ht,_,hy,e.trans (pairSet_congr (.refl _) t)⟩

end IU1794.Extension.Internal.Ordinary.Total
end
