import IU862BridgeNat

open IU16410 IU823FO IU882
noncomputable section
namespace IU862.Native.Bridge
universe u
open IU822Internal
variable {M : Model.{u}}

open IU862.Native.Iteration

theorem graph_app {f : N M → N M} {z : M.obj} (g : IU823FO.Graph f z) (i : N M)
    {b : M.obj} : app z i.v b ↔ b = (f i).v := by
  rw [app_iff,g]
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨e,v⟩ := op_inj h
    obtain rfl := N.ext e
    exact v
  · rintro rfl
    exact ⟨_,rfl⟩

theorem graph_maps {f : N M → N M} {z : M.obj} (g : IU823FO.Graph f z) {Y : M.obj}
    (hY : ∀ i, M.mem (f i).v Y) : Maps M M.omega Y z := by
  apply graph_iff.mp
  constructor
  · intro p hp
    obtain ⟨i,rfl⟩ := (g _).mp hp
    exact ⟨i.v, (f i).v,i.ok,hY i,ordered_iff.mpr rfl⟩
  · intro x hx
    let i : N M := ⟨x,hx⟩
    exact ⟨(f i).v,(graph_app g i).mpr rfl,fun _ h => (graph_app g i).mp h⟩

theorem maps_graph {z : M.obj} (g : Maps M M.omega M.omega z) :
    IU823FO.Graph (val M z) z := by
  intro p
  rw [g.1]
  have eq (i : N M) : (val M z i).v = IU823FO.read M z i.v :=
    ((app_val g i.ok).mp ((app_read g).mpr ⟨i.ok,rfl⟩)).symm
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,congrArg (M.ordered x) (eq ⟨x,hx⟩).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.v,i.ok,congrArg _ (eq i)⟩

theorem baire_iff {z : M.obj} : baire z ↔ IU823FO.Graph (val M z) z := by
  constructor
  · rintro ⟨w,hw,g⟩
    obtain rfl := omega_iff.mp hw
    exact maps_graph (graph_iff.mp g)
  · intro g
    exact ⟨_, native_omega M,graph_iff.mpr (graph_maps g (fun i => (val M z i).ok))⟩

theorem bit_iff {b : M.obj} : IU822Internal.bit b ↔ b = M.empty ∨ b = (1 : N M).v := by
  simp only [IU822Internal.bit,zero_iff,succ_iff,exists_eq_left]
  rfl

def encode (r : IU823FO.Real M) : M.obj := graphOf (IU823FO.bit r)
def decode (M : Model.{u}) (z : M.obj) : IU823FO.Real M := tape (val M z)

theorem encode_graph (r : IU823FO.Real M) : Graph (IU823FO.bit r) (encode r) :=
  (bitIn r).graph

theorem encode_binary (r : IU823FO.Real M) : binary (encode r) := by
  let t := M.pair M.empty (1 : N M).v
  refine ⟨_,t,native_omega M,fun b => (M.pair_spec _ _ b).trans bit_iff.symm,
    graph_iff.mpr (graph_maps (encode_graph r) ?_)⟩
  intro i
  apply (M.pair_spec _ _ _).mpr
  unfold IU823FO.bit
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem decode_encode (r : IU823FO.Real M) : decode M (encode r) = r := by
  unfold decode
  rw [(encode_graph r).fun_eq]
  apply IU823FO.Real.by_bit
  intro i
  rw [(bitIn r).bit_tape]
  unfold IU823FO.bit IU823FO.bool
  have hn : (1 : N M) ≠ 0 := sn _
  by_cases e : M.mem i.v r.v <;> simp [e,hn]

theorem encode_inj {r s : IU823FO.Real M} (h : encode r = encode s) : r = s := by
  simpa only [decode_encode] using congrArg (decode M) h

theorem encode_decode {z : M.obj} (hz : binary z) : encode (decode M z) = z := by
  obtain ⟨w,t,hw,ht,g⟩ := hz
  obtain rfl := omega_iff.mp hw
  have G := graph_iff.mp g
  have ht' (x : M.obj) (h : M.mem x t) : M.mem x M.omega := by
    rcases bit_iff.mp ((ht x).mp h) with rfl|rfl
    · exact (0 : N M).ok
    · exact (1 : N M).ok
  have f := maps_graph (z := z) ⟨G.1,fun i hi => ht' _ (G.2 i hi)⟩
  have ih : Inside (val M z) := ⟨z,f⟩
  have e : IU823FO.bit (decode M z) = val M z := by
    funext i
    rw [decode,ih.bit_tape]
    have mem_t := G.2 _ i.ok
    have app_i := (graph_app f i).mp ((app_read G).mpr ⟨i.ok,rfl⟩)
    rw [app_i] at mem_t
    rcases bit_iff.mp ((ht _).mp mem_t) with h|h
    · rw [show val M z i = 0 from N.ext h]; exact ite_eq_left rfl
    · rw [show val M z i = 1 from N.ext h]; exact ite_eq_right (sn _)
  exact (encode_graph _).eq (e.symm ▸ f)

theorem binary_iff {z : M.obj} : binary z ↔ ∃ r : IU823FO.Real M, z = encode r :=
  ⟨fun h => ⟨_,(encode_decode h).symm⟩,by rintro ⟨r,rfl⟩; exact encode_binary r⟩

variable {Γ : Type u} {A : Ctx M Γ}

theorem vEncode {r : Γ → IU823FO.Real M} (d : RV A r) :
    V A (fun t => encode (r t)) := d.bit.graph

theorem vDecode {f : Γ → M.obj} (d : V A f) :
    RV A (fun t => decode M (f t)) := (FnV.rd d).tape

def bits (M : Model.{u}) := collect M (fun z => binary z)

theorem bits_spec (z : M.obj) : M.mem z (bits M) ↔ binary z := by
  apply collect_spec
  obtain ⟨s,e⟩ := IU823FO.replace (C M) (vEncode (RV.view (V.root M)))
  refine ⟨s,fun t => (e t).trans (Iff.trans ?_ binary_iff.symm)⟩
  constructor
  · rintro ⟨x,_,hx⟩
    exact ⟨_,hx⟩
  · rintro ⟨r,rfl⟩
    exact ⟨r.v,(M.power_spec _ _).mpr r.sub,by rw [view_eq]⟩

theorem graph_equivalence (M : Model.{u}) :
    ∃ f g, Maps M (C M) (bits M) f ∧ Maps M (bits M) (C M) g ∧
      (∀ r : IU823FO.Real M, IU823FO.read M f r.v = encode r) ∧
      (∀ z, binary z → IU823FO.read M g z = (decode M z).v) ∧
      (∀ x, M.mem x (C M) → IU823FO.read M g (IU823FO.read M f x) = x) ∧
      ∀ z, M.mem z (bits M) → IU823FO.read M f (IU823FO.read M g z) = z := by
  obtain ⟨f,hf,ef⟩ := IU882.realize (C M) (bits M) _ (vEncode (RV.view (V.root M)))
    (fun _ _ => (bits_spec _).mpr (encode_binary _))
  obtain ⟨g,hg,eg⟩ := IU882.realize (bits M) (C M) _ (vDecode (V.root M)).v
    (fun x _ => (M.power_spec _ _).mpr (decode M x).sub)
  have enc (r : IU823FO.Real M) : IU823FO.read M f r.v = encode r := by
    rw [ef _ ((M.power_spec _ _).mpr r.sub),view_eq]
  refine ⟨f,g,hf,hg,enc,fun z hz => eg z ((bits_spec _).mpr hz),?_,?_⟩
  · intro x hx
    let r : IU823FO.Real M := ⟨x,(M.power_spec _ _).mp hx⟩
    rw [eg _ (hf.2 _ hx)]
    change (decode M (IU823FO.read M f r.v)).v = r.v
    rw [enc,decode_encode]
  · intro z hz
    rw [eg _ hz,enc,encode_decode ((bits_spec _).mp hz)]

open IU862.Native.Iteration.Raw IU822Internal.DiagProb

theorem agrees_iff (x y : IU823FO.Real M) (n : N M) :
    agrees (encode x) (encode y) n.v ↔ TapePrefix M n x y := by
  constructor
  · intro h i hi
    apply N.ext
    exact (graph_app (encode_graph y) i).mp
      ((h i.v hi _).mp ((graph_app (encode_graph x) i).mpr rfl))
  · intro h i hi b
    let j : N M := ⟨i,nat_sub_omega n i hi⟩
    exact (graph_app (encode_graph x) j).trans
      ((iff_of_eq (congrArg (fun t : N M => b = t.v) (h j hi))).trans
        (graph_app (encode_graph y) j).symm)

end IU862.Native.Bridge
end
