import SharpActualEMRegisterPrefix
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}
  {U A E D I S R W E' D' I' S' R' W' O O' P Plus P' Plus' : V.obj}

/-- The identity comparison uses the entire literal stock, not just
the codes externally named by a standard formula. -/
theorem sharp_actual_em_common_rows
    (old : SharpEMReads G U A E D I S R W)
    (new : SharpEMReads G U A E' D' I' S' R' W') :
    ∀ c a x, V.mem c G.C → V.Map a V.omega U → V.mem x U →
      (V.atPair R (V.ordered c a) x ↔ V.atPair R' (V.ordered c a) x) := by
  obtain ⟨F,r⟩ := V.relate U U (V.env U) (fun s => s 0 = s 1) (by int16410)
  change V.Rel U U F (fun x y => x = y) at r
  obtain ⟨fm,f⟩ := r.map (fun x xu => ⟨x,xu,rfl,fun _ _ e => e.symm⟩)
  have fi : V.InjOn F U := fun x y xu yu eq => (f _ xu).trans (eq.trans (f _ yu).symm)
  have fo : V.Onto F U U := fun x xu => ⟨x,xu,(f _ xu).symm⟩
  have mem (x y : V.obj) (xu : V.mem x U) (yu : V.mem y U) :
      V.mem (V.app F x) (V.app F y) ↔ V.mem x y := by rw [← f _ xu,← f _ yu]
  have mark (x : V.obj) (xu : V.mem x U) : V.mem (V.app F x) A ↔ V.mem x A := by rw [← f _ xu]
  have h := sharp_actual_em_all_code_collapse old new (fun _ h => h) fm fi fo mem mark
    (fun _ _ _ _ h => h)
  intro c a x cc am xu
  rw [old.inst _ _ _ cc am xu,new.inst _ _ _ cc am xu]
  refine exists_congr fun b => and_congr_right fun bm => and_congr Iff.rfl (h c b b cc bm bm ?_)
  intro n y z ny nz
  exact (r.2 _ _ (pair_domain bm ny).2 (pair_domain bm nz).2).mpr
    ((map_at bm ny).symm.trans (map_at bm nz))

theorem sharp_actual_em_common_selector
    (old : SharpEMReads G U A E D I S R W)
    (new : SharpEMReads G U A E' D' I' S' R' W')
    (left : SharpEMChoice V D U O R P Plus)
    (right : SharpEMChoice V D' U O' R' P' Plus')
    (ord : ∀ x y, V.mem x U → V.mem y U → (V.atPair O x y ↔ V.atPair O' x y)) :
    ∀ c a, V.mem c G.C → V.Map a V.omega U →
      let k := V.ordered c a
      (V.mem k P ↔ V.mem k P') ∧ (V.mem k P → V.app Plus k = V.app Plus' k) := by
  intro c a cc am
  let k := V.ordered c a
  have rd := sharp_actual_em_common_rows old new c a
  have dk : V.mem k D := (old.nodes k).mpr ⟨_,_,cc,(old.env _).mpr am,rfl⟩
  have dk' : V.mem k D' := (new.nodes k).mpr ⟨_,_,cc,(new.env _).mpr am,rfl⟩
  have dom : V.mem k P ↔ V.mem k P' := by
    rw [left.dom,right.dom]
    exact and_congr (iff_of_true dk dk') (exists_congr fun x =>
      and_congr_right fun xu => rd x cc am xu)
  refine ⟨dom,fun kp => ?_⟩
  obtain ⟨_,xu,rx,mn⟩ := (left.graph _ _).mp (left.map.2 k kp).2
  apply Eq.symm
  apply map_at right.map
  apply (right.graph _ _).mpr
  refine ⟨dom.mp kp,xu,(rd _ cc am xu).mp rx,fun y yu hy => ?_⟩
  exact (mn _ yu ((rd y cc am yu).mpr hy)).imp id ((ord _ _ xu yu).mp)

theorem sharp_actual_em_common_registers
    {N M Fix Codes Words Default Result Codes' Words' Result' B : V.obj}
    (old : SharpEMReads G U A E D I S R W)
    (new : SharpEMReads G U A E' D' I' S' R' W')
    (left : SharpEMChoice V D U O R P Plus)
    (right : SharpEMChoice V D' U O' R' P' Plus')
    (ord : ∀ x y, V.mem x U → V.mem y U → (V.atPair O x y ↔ V.atPair O' x y))
    (run : SharpEMRegisterRun V N U Fix Codes Words P Plus Default Result)
    (next : SharpEMRegisterRun V M U Fix Codes' Words' P' Plus' Default Result')
    (ob : V.Ordinal B) (bn : V.sub B N) (bm : V.sub B M)
    (cc : ∀ i, V.mem i B → V.mem (V.app Codes i) G.C ∧ V.app Codes i = V.app Codes' i)
    (ww : ∀ i, V.mem i B → V.app Words i = V.app Words' i)
    (legal : ∀ i, V.mem i B → ∃ K, sharpTermTaggedWord V K i Fix ∧ V.Map (V.app Words i) V.omega K) :
    ∀ i, V.mem i B → V.app Result i = V.app Result' i :=
  sharp_actual_em_register_prefix run next ob bn bm cc ww legal left.map right.map
    (sharp_actual_em_common_selector old new left right ord)

end IU13B2.Dyadic.InternalTree.Loom
