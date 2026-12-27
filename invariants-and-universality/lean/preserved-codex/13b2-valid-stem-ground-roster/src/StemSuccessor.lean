import StemGround
/-! Internal second antichains on the refreshed carrier. The book,
decoder and order name are chosen in the ground, before the generic.
No claim about predensity or about a ground second order is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.StemCode
variable {V : ZFCModel.{0}}

variable {G : Set V.obj}

theorem successor_ground_rosters (A : Stock V) {N π f d : V.obj} (h : EdgeName A N)
    (p : Book V A.Q π f) (a : Decoder V A.Q π f d) (g : Generic (first V) G)
    {U : (Ext g).obj} (u : InternalAnti (refresh A g) (g.name N) U) :
    ∃ B T j, Bank (Ext g) B ∧ (Ext g).sub B (refresh A g).tags ∧ Count (Ext g) B ∧
      ValidStems (refresh A g) T ∧
      (∀ s, (Ext g).mem s T → (Ext g).sub s B ∧ FiniteSet (Ext g) s) ∧
      Count (Ext g) T ∧ Projection (Ext g) U T j ∧ Count (Ext g) U ∧
      (∃ L, Roster (Ext g) U L) ∧
      ∀ L, Roster (Ext g) U L → GroundCopy g A.Q π f d U L := by
  obtain ⟨B,b,s,c⟩ := rounded_bank (refresh A g)
  obtain ⟨T,j,L,t,l,v,k,r⟩ := successor_roster A h g u
  exact ⟨B,T,j,b,s,c,t,fun _ e => valid_sub t b e,l,v,k,⟨L,r⟩,fun _ w => ground_copy g p a u.1 w⟩

theorem valid_stem_ground_code (A : Stock V) :
    ∃ N π f d, EdgeName A N ∧ Book V A.Q π f ∧ Decoder V A.Q π f d ∧
      ∀ (G : Set V.obj) (g : Generic (first V) G),
        let e := emb g
        Book (Ext g) (refresh A g).Q (e.j π) (e.j f) ∧
        Decoder (Ext g) (refresh A g).Q (e.j π) (e.j f) (e.j d) ∧
        (∀ u R, (Ext g).atPair (e.j d) u R ↔
          ∃ r, V.mem r (C V) ∧ e.j r = u ∧ e.j (V.app d r) = R) ∧
        (∀ q t, (Ext g).atPair (g.name N) q t ↔ Refines (successor A g) q t) ∧
        ∀ U, InternalAnti (refresh A g) (g.name N) U →
          (∃ T j, ValidStems (refresh A g) T ∧ Count (Ext g) T ∧ Projection (Ext g) U T j) ∧
          Count (Ext g) U ∧ (∃ L, Roster (Ext g) U L) ∧
          ∀ L, Roster (Ext g) U L → GroundCopy g A.Q π f d U L := by
  obtain ⟨N,h⟩ := edge_name A
  obtain ⟨π,f,p⟩ := book_exists A
  obtain ⟨d,a⟩ := decoder_exists V A.Q π f
  refine ⟨N,π,f,d,h,p,a,?_⟩
  intro G g
  refine ⟨lift_book g p,lift_decoder g a,decoder_graph g a,edge_valuation A h g,?_⟩
  intro U u
  obtain ⟨_,T,j,_,_,_,t,_,c,v,k,r,w⟩ := successor_ground_rosters A h p a g u
  exact ⟨⟨T,j,t,c,v⟩,k,r,w⟩

end IU13B2.Dyadic.StemCode
