import IU13BMountIssued
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

variable {κ Λ ρ σ Q L Z W U B l r : M.obj}

/-- The coordinate pair must reach every new support label, including
those outside the image of the old support. -/
theorem joint_labels (e : Elementary M Y X σ) (ty : M.isTrans Y) (tx : M.isTrans X)
    (ry : M.mem ρ Y) (ay : M.mem A Y) (by' : M.mem B Y)
    (q : ∀ i j, M.mem i ρ → M.mem j ρ →
      ∃ d, M.mem d ρ ∧ M.atPair A d i ∧ M.atPair B d j) :
    ∀ i j, M.mem i (M.app σ ρ) → M.mem j (M.app σ ρ) →
      ∃ d, M.mem d (M.app σ ρ) ∧ M.atPair (M.app σ A) d i ∧ M.atPair (M.app σ B) d j := by
  have a := graphIn_adm M 1 5 3 (by decide) (by decide) (by decide)
  have b := graphIn_adm M 2 5 4 (by decide) (by decide) (by decide)
  have z := e.transfer3 (((member M 3 0).imp (((member M 4 0).imp
    (((member M 5 0).and (a.and b)).some 5)).all 4)).all 3) ry ay by'
  intro i j ir jr
  have u := tx _ (e.1.2 _ ry).1 _ ir
  have v := tx _ (e.1.2 _ ry).1 _ jr
  obtain ⟨d,dx,dr,h,k⟩ := z.mp (by
    intro x xy xr y yy yr
    obtain ⟨d,dr,s,t⟩ := q x y xr yr
    have dy := ty _ ry _ dr
    exact ⟨d,dy,dr,(graphIn_iff ty ay dy xy).mpr s,(graphIn_iff ty by' dy yy).mpr t⟩)
    _ u ir _ v jr
  exact ⟨d,dr,(graphIn_iff tx (e.1.2 _ ay).1 dx u).mp h,
    (graphIn_iff tx (e.1.2 _ by').1 dx v).mp k⟩

theorem Decoder.image (d : Decoder M Y κ ρ E F l r) (t : TwoStocks M Y κ ρ E F)
    (e : Elementary M Y X σ) (ty : M.isTrans Y) (tx : M.isTrans X)
    (ky : M.mem κ Y) (ry : M.mem ρ Y) (ey : M.mem E Y) (fy : M.mem F Y)
    (nr : M.mem M.omega ρ) (z : AgreeOn M X Q (M.app σ κ) L) (kl : M.sub (M.app σ κ) L) :
    Decoder M Q (M.app σ κ) (M.app σ ρ) (M.app σ E) (M.app σ F) (M.app σ l) (M.app σ r) := by
  obtain ⟨_,A,B,_,a,b,_,_⟩ := d.cover _ _ nr nr
  obtain ⟨_,_,m,_,_⟩ := t.binary
  have ay := edge_mem ty fy a
  have by' := edge_mem ty fy b
  have target := joint_labels e ty tx ry ay by' (by
    intro i j u v
    obtain ⟨s,_,_,sr,p,q,f,g⟩ := d.cover _ _ u v
    have p' := (map_at m p).symm.trans (map_at m a)
    have q' := (map_at m q).symm.trans (map_at m b)
    exact ⟨s,sr,p' ▸ f,q' ▸ g⟩)
  have g {f} (a : M.mem f Y) (w : M.Map f κ κ) :
      M.mem (M.app σ f) Q ∧ M.Map (M.app σ f) (M.app σ κ) (M.app σ κ) := by
    have s := RankSets.elementary_literal_map_image e ty tx ky ky a w
    refine ⟨(z.square kl ?_).mp (e.1.2 _ a).1,s⟩
    intro p h
    obtain ⟨i,ik,rfl⟩ := s.1 _ h
    exact ⟨_,_,ik,(s.2 _ ik).1,rfl⟩
  obtain ⟨u,p⟩ := g d.left d.fst
  obtain ⟨v,q⟩ := g d.right d.snd
  refine ⟨u,v,p,q,elementary_atPair_image e ty tx ey ky ry d.full,?_⟩
  intro i j ir jr
  obtain ⟨s,sr,h,k⟩ := target i j ir jr
  exact ⟨s,_,_,sr,elementary_atPair_image e ty tx fy d.left ay a,
    elementary_atPair_image e ty tx fy d.right by' b,h,k⟩
end IU13B1.Neeman
