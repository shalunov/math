import IU13BDerivedBranch

namespace IU13B1.Derived
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M : ZFCModel.{0}} {X N j A B U a b d f g t R S Y H κ δ l z : M.obj}
set_option maxHeartbeats 2300000

/-- Coherent seeds for one relation, possibly at a different strongness
witness for each sequence. The path and the full internal omega are in M. -/
theorem realize (h : Domain M X N j κ) (o : M.mem M.omega κ) (q : M.mem R X)
    (v : M.Map f M.omega (M.power κ)) (ma : M.mem a N) (m : M.Map a M.omega (M.app j κ))
    (e : ∀ i, M.mem i M.omega →
      M.atPair (M.app j R) (M.app a i) (M.app a (M.succ i)))
    (s : ∀ i, M.mem i M.omega → M.mem (M.app a i) (M.app j (M.app f i))) :
    ∃ b, M.Map b M.omega κ ∧ ∀ i, M.mem i M.omega →
      M.mem (M.app b i) (M.app f i) ∧ M.atPair R (M.app b i) (M.app b (M.succ i)) := by
  have mf : M.mem f X := by
    apply h.maps
    intro t w
    obtain ⟨i,b,rfl⟩ := v.1 _ w
    exact ⟨_,_,h.ord.1 _ o _ b,(M.laws.power_spec _ _).mp (v.2 _ b).1,rfl⟩
  have mx := h.source _ h.point _ o
  have t := h.elem.transfer3 (chain_formula M) mx q mf
  have n := h.target
  have w := h.fixed _ o
  change Chain M X M.omega R f ↔ Chain M N (M.app j M.omega) (M.app j R) (M.app j f) at t
  rw [w] at t
  apply chain_path h.source mx q mf v
  apply t.mpr
  have on : M.mem M.omega N := w ▸ (h.elem.1.2 _ mx).1
  have z₀ := (h.elem.1.2 _ h.point).1
  refine ⟨a,ma,?_⟩
  intro i ix hi
  have p := h.elem.atPair h.source n mf (v.2 _ hi).2
  rw [h.fixed _ (h.ord.1 _ o _ hi)] at p
  have g := (h.elem.1.2 _ mf).1
  have yi := n _ z₀ _ (m.2 _ hi).1
  have i₁ := M.laws.infinity.1.2 _ hi
  have si := n _ on _ i₁
  have zi := n _ z₀ _ (m.2 _ i₁).1
  have l := Emb.edge_mem n g p
  exact ⟨_,l,_,yi,_,si,_,zi,(Emb.link_iff n g ix l).mpr p,
    (Emb.link_iff n ma ix yi).mpr (m.2 _ hi).2,s _ hi,fun _ _ => M.mem_succ _ _,
    (Emb.link_iff n ma si zi).mpr (m.2 _ i₁).2,
    (Emb.link_iff n (h.elem.1.2 _ q).1 yi zi).mpr (e _ hi),
    fun _ u d => (map_at m ((Emb.link_iff n ma ix u).mp d)).symm⟩

end IU13B1.Derived
