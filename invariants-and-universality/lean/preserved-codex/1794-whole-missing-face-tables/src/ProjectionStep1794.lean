import IncidenceSet1794

/-! All of the successor projection graphs are formed inside V. Surjectivity onto the tagged faces gives their size bound. -/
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

theorem Ground.extend_edges [Finite I] (d : Ground V) (x : Tuple X) (ne : ¬a.Equiv b)
    (ho : omegaCode ∈ V) (ha : a ∈ V) (hb : b ∈ V)
    (hs : l₀.nodes ∈ V) (ht : l₀.ports ∈ V) (he : l₀.edges ∈ V)
    (hy : Y ∈ V) : (extendCodes l₀ Y ne).edges ∈ V := by
  have hi : keys (Option I) ∈ V := d.positions ho
  have hu := d.cartesian_in hs hy (extend_cart l₀ Y ne)
  have hv := d.ports_in x ne ha hb hs ht hy
  apply d.edge_union hu
  intro i
  cases i with
  | none =>
    let f (z t : Obj.{u}) := ∃ u ∈ l₀.nodes, ∃ y ∈ Y,
      z.Equiv (pairSet u y) ∧ t.Equiv (pairSet a u)
    apply d.one_section hi hu hv _ f
    · unfold Binary f;ground_formula
    · intro t z _
      constructor
      · rintro ⟨_,_,_,_,e,r⟩
        exact r.trans (pairSet_congr (.refl _) (groundPair_inj e).1.symm)
      · exact fun e => ⟨_,l₀.node.inside (front t),_,repr_mem (C := Y) (R := Y) (t none),
          .refl _,e⟩
    · rintro _ _ _ _ ex ey ⟨_,hu,_,hy,m,n⟩
      exact ⟨_,hu,_,hy,ex.symm.trans m,ey.symm.trans n⟩
  | some i =>
    have iv := d.trans (d.positions ho) ((keys_enum _).inside i)
    let f (z t : Obj.{u}) := ∃ u ∈ l₀.nodes, ∃ y ∈ Y, ∃ w ∈ l₀.ports,
      z.Equiv (pairSet u y) ∧ tag3 u (Raw.label i) w ∈ l₀.edges ∧
      t.Equiv (pairSet b (pairSet w y))
    apply d.one_section hi hu hv _ f
    · unfold Binary f tag3;ground_formula
    · intro t z _
      constructor
      · rintro ⟨_,_,_,_,_,_,e,h,r⟩
        obtain ⟨eu,ey⟩ := groundPair_inj e
        have ew := (l₀.edge (front t) i _).mp ((PSet.Mem.congr_left
          (pairSet_congr (pairSet_congr eu (.refl _)) (.refl _))).mpr h)
        exact r.trans (pairSet_congr (.refl _) (pairSet_congr ew ey.symm))
      · exact fun e => ⟨_,l₀.node.inside (front t),_,repr_mem (C := Y) (R := Y) (t none),
          _,l₀.port.inside (tag X (front t) i),.refl _,(l₀.edge _ _ _).mpr (.refl _),e⟩
    · rintro _ _ _ _ ex ey ⟨_,hu,_,hy,_,hw,m,h,n⟩
      exact ⟨_,hu,_,hy,_,hw,ex.symm.trans m,h,ey.symm.trans n⟩

theorem Ground.port_bound (d : Ground V) (x : Tuple X)
    (ht : l₀.ports ∈ V) (he : l₀.edges ∈ V)
    (hw : W ∈ V) (pr : Cartesian l₀.nodes (keys I) W) : SetAtMost V l₀.ports W := by
  apply d.map_bound hw ht (fun z t => pairSet z t ∈ l₀.edges)
  · unfold Binary;ground_formula
  · exact fun _ _ _ _ a b => (PSet.Mem.congr_left (pairSet_congr a b)).mp
  · intro z h a _ b _ m n
    obtain ⟨_,hx,_,hi,e⟩ := (pr _).mp h
    obtain ⟨v,ev⟩ := (l₀.node.all _).mp hx
    obtain ⟨i,ei⟩ := ((keys_enum _).all _).mp hi
    have r := e.trans (pairSet_congr ev ei)
    exact ((l₀.edge v i _).mp ((PSet.Mem.congr_left (pairSet_congr r (.refl _))).mp m)).trans
      ((l₀.edge v i _).mp ((PSet.Mem.congr_left (pairSet_congr r (.refl _))).mp n)).symm
  · intro z h
    obtain ⟨v,i,e⟩ := l₀.cover_port x h
    exact ⟨_,(pr _).mpr ⟨_,l₀.node.inside v,_,(keys_enum _).inside i,.refl _⟩,
      (l₀.edge _ _ _).mpr e⟩

end IU1794.Extension.Internal.Ordinary.Total
end
