import IU13BMountIndex
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}

theorem Local.bounded_chart (h : Local M Y) (b : Bounds M Y) (ky : M.mem κ Y) (ly : M.mem L Y)
    (ry : M.mem ρ Y) (ey : M.mem E Y) (kl : M.sub κ L) :
    ∃ V, M.mem V Y ∧ LowTerms M Y κ L ρ E V := by
  obtain ⟨I,iy,i⟩ := h.square ly
  obtain ⟨U,uy,u⟩ := h.toStocks.internal_power iy
  obtain ⟨B,by',w,t⟩ := b _ (h.pair uy ry)
  have ub := t _ w U ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  have rb := t _ w ρ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨W,wy,r⟩ := h.square by'
  have p := h.ordered (h.ordered ky ly) (h.ordered ry ey)
  obtain ⟨V,vy,v⟩ := h.sep wy p (PackedRow M) (packed_adm M)
  refine ⟨V,vy,fun z => ?_⟩
  rw [v]
  constructor
  · exact fun a => (packed_iff h.toFiniteCore ky ly ry ey (h.trans _ wy _ a.1)).mp a.2
  intro m
  have zw : M.mem z W := by
    obtain ⟨f,a,D,C,fy,ar,d,_,_,rfl⟩ := m
    have fu : M.mem f U := by
      refine (u _).mpr ⟨fy,fun x xf => ?_⟩
      obtain ⟨j,dj,rfl⟩ := d.2.map.1 _ xf
      exact (i _).mpr ⟨_,_,kl _ (d.1 _ dj),(d.2.map.2 _ dj).1,rfl⟩
    exact (r _).mpr ⟨_,_,t _ ub _ fu,t _ rb _ ar,rfl⟩
  exact ⟨zw,(packed_iff h.toFiniteCore ky ly ry ey (h.trans _ wy _ zw)).mpr m⟩
end IU13B1.Neeman
