import IU13BNativePayoffHitScan
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.StemCode
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective

namespace IU13B1.Skipped
variable {V : ZFCModel.{0}} {π : V.obj} {Γ : Type} {ρ : Γ → Nat → V.obj}

def NativeTotalGraph (V : ZFCModel.{0}) (π z : V.obj) :=
  ∀ i, V.mem i V.omega →
    (∃ j, V.mem j V.omega ∧ Bit V π z i j) ∧
    ∀ j, V.mem j V.omega → ∀ k, V.mem k V.omega →
      Bit V π z i j → Bit V π z i k → j = k

theorem native_total_graph_scan (π : V.obj) {z : V.obj → V.obj} (rz : Register V z) :
    ScanTest V ρ (fun _ r => NativeTotalGraph V π (z r)) := by
  unfold NativeTotalGraph
  apply ScanTest.all
  apply ScanTest.both
  · apply ScanTest.some
    exact rz.bit π (Label.top _).prev (Label.top _)
  apply ScanTest.all
  apply ScanTest.all
  apply ScanTest.imp (rz.bit π (Label.top _).prev.prev (Label.top _).prev)
  apply ScanTest.imp (rz.bit π (Label.top _).prev.prev (Label.top _))
  exact ScanTest.equal (Label.top _).prev (Label.top _)

theorem native_decode_graph {z : V.obj} (h : NativeTotalGraph V π z) :
    ∃ f, V.Map f V.omega V.omega ∧
      ∀ i j, V.mem i V.omega → V.mem j V.omega → (Bit V π z i j ↔ V.atPair f i j) := by
  obtain ⟨f,r⟩ := V.relate V.omega V.omega (push π (V.env z))
    (fun s => Bit V (s 2) (s 3) (s 0) (s 1)) (by unfold Bit Address; sets16410)
  change V.Rel V.omega V.omega f (fun i j => Bit V π z i j) at r
  obtain ⟨m,_⟩ := r.map (by
    intro i iw
    obtain ⟨⟨j,jw,b⟩,u⟩ := h i iw
    exact ⟨j,jw,b,fun k kw p => u _ kw _ jw p b⟩)
  exact ⟨f,m,fun i j iw jw => (r.2 _ _ iw jw).symm⟩

theorem native_encode_graph {f : V.obj} (grid : Grid V π) (m : V.Map f V.omega V.omega) :
    ∃ z, real V z ∧ NativeTotalGraph V π z ∧
      ∀ i j, V.mem i V.omega → V.mem j V.omega → (Bit V π z i j ↔ V.atPair f i j) := by
  obtain ⟨z,h⟩ := V.cut V.omega (push π (V.env f))
    (fun s => ∃ i j, Address V (s 1) i j (s 0) ∧ V.atPair (s 2) i j) (by unfold Address; sets16410)
  change ∀ c, V.mem c z ↔ V.mem c V.omega ∧
    ∃ i j, Address V π i j c ∧ V.atPair f i j at h
  have exact' (i j : V.obj) (iw : V.mem i V.omega) (jw : V.mem j V.omega) :
      Bit V π z i j ↔ V.atPair f i j := by
    constructor
    · rintro ⟨c,hc,ad⟩
      obtain ⟨_,i',j',ad',r⟩ := (h _).mp hc
      obtain ⟨rfl,rfl⟩ := grid.unique ad ad'
      exact r
    · intro r
      obtain ⟨c,cw,ad⟩ := grid.total iw jw
      exact ⟨c,(h _).mpr ⟨cw,i,j,ad,r⟩,ad⟩
  refine ⟨z,(V.laws.power_spec _ _).mpr (fun c hc => ((h c).mp hc).1),?_ ,exact'⟩
  intro i iw
  exact ⟨⟨_,(m.2 _ iw).1,(exact' _ _ iw (m.2 _ iw).1).mpr (m.2 _ iw).2⟩,
    fun j jw k kw a b => (map_at m ((exact' _ _ iw jw).mp a)).symm.trans (map_at m ((exact' _ _ iw kw).mp b))⟩

end IU13B1.Skipped
