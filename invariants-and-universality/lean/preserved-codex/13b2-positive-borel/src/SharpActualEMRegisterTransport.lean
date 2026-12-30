import SharpActualEMRegisterTables
import SharpActualEMOperandChange
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}
  {U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J : V.obj}
  {N Fix Codes Words Default Result : V.obj}

theorem sharp_actual_em_map_after {N H T F X : V.obj}
    (fm : V.Map F H T) (xm : V.Map X N H) :
    ∃ B, V.Map B N T ∧ ∀ i, V.mem i N → V.app B i = V.app F (V.app X i) := by
  obtain ⟨B,r⟩ := V.relate N T (push X (V.env F))
    (fun s => ∃ x, V.atPair (s 2) (s 0) x ∧ V.atPair (s 3) x (s 1)) (by int16410)
  change V.Rel N T B (fun i y => ∃ x, V.atPair X i x ∧ V.atPair F x y) at r
  obtain ⟨bm,rb⟩ := r.map (fun i hi => by
    obtain ⟨xh,ix⟩ := xm.2 i hi
    exact ⟨_,(fm.2 _ xh).1,⟨_,ix,(fm.2 _ xh).2⟩,fun y _ ⟨x,h,k⟩ =>
      (map_at fm k).symm.trans (congrArg (V.app F) (map_at xm h).symm)⟩)
  refine ⟨B,bm,fun i hi => ?_⟩
  obtain ⟨x,ix,xy⟩ := rb _ hi
  exact (map_at fm xy).symm.trans (congrArg (V.app F) (map_at xm ix).symm)

/-- The collapsed choice is made on the new literal truth table.
It agrees on every assignment in the hull, including undefined rows. -/
theorem sharp_actual_em_target_choice
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J)
    (wo : sharpEMMinima V U O) :
    ∃ O' P' Plus', sharpEMMinima V T O' ∧
      (∀ x y, V.mem x H → V.mem y H →
        (V.atPair O' (V.app F x) (V.app F y) ↔ V.atPair O x y)) ∧
      SharpEMChoice V D' T O' R' P' Plus' ∧
      ∀ c a, V.mem c G.C → V.mem a Y →
        let k := V.ordered c a
        let k' := V.ordered c (V.app J a)
        (V.mem k P ↔ V.mem k' P') ∧
        (V.mem k P → V.atPair Plus' k' (V.app F (V.app Plus k))) := by
  obtain ⟨O',wo',agree,read⟩ := sharp_actual_em_descend_selector q wo
  obtain ⟨P',Plus',choice⟩ := sharp_actual_em_choice wo' D' R'
  refine ⟨O',P',Plus',wo',agree,choice,fun c a cc ay => ?_⟩
  obtain ⟨dom,get⟩ := read c a cc ay
  have dk := (q.new.nodes (V.ordered c (V.app J a))).mpr ⟨_,_,cc,(q.transport.2 a ay).1,rfl⟩
  have iff : V.mem (V.ordered c a) P ↔ V.mem (V.ordered c (V.app J a)) P' := by
    rw [choice.dom]
    exact dom.trans ⟨fun h => ⟨dk,h⟩, And.right⟩
  refine ⟨iff,fun h => ?_⟩
  obtain ⟨xh,rx,mn⟩ := get h
  exact (choice.graph _ _).mpr ⟨iff.mp h,(q.map.2 _ xh).1,rx,mn⟩

/-- The image of the actual finished register graph satisfies every
instruction of the retargeted tape over T. -/
theorem sharp_actual_em_register_change {Fix' Words' : V.obj}
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J)
    (wo : sharpEMMinima V U O) (on : V.Ordinal N) (codes : V.Map Codes N G.C)
    (fix : V.sub Fix H)
    (dh : V.mem Default H)
    (legal : ∀ i, V.mem i N → ∃ K, sharpTermTaggedWord V K i Fix ∧ V.Map (V.app Words i) V.omega K)
    (new : ∀ i, V.mem i N → ∃ K, sharpTermTaggedWord V K i Fix' ∧ V.Map (V.app Words' i) V.omega K)
    (change : sharpEMOperandChange V N Fix F Words Words')
    (run : SharpEMRegisterRun V N U Fix Codes Words P Plus Default Result) :
    ∃ O' P' Plus' B, sharpEMMinima V T O' ∧
      (∀ x y, V.mem x H → V.mem y H →
        (V.atPair O' (V.app F x) (V.app F y) ↔ V.atPair O x y)) ∧
      SharpEMChoice V D' T O' R' P' Plus' ∧
      SharpEMRegisterRun V N T Fix' Codes Words' P' Plus' (V.app F Default) B ∧
      ∀ i, V.mem i N → V.app B i = V.app F (V.app Result i) := by
  obtain ⟨O',P',Plus',wo',agree,choice,read⟩ := sharp_actual_em_target_choice q wo
  have rm := sharp_actual_em_register_closed run on fix dh legal q.hull.choice.map q.hull.closed
  obtain ⟨B,bm,app⟩ := sharp_actual_em_map_after q.map rm
  refine ⟨O',P',Plus',B,wo',agree,choice,⟨bm,?_⟩,app⟩
  intro i hi
  obtain ⟨a,am,mov,lit,value⟩ := run.step i hi
  have ah : V.Map a V.omega H := by
    refine ⟨am.1,fun n nn => ⟨?_,(am.2 _ nn).2⟩⟩
    obtain ⟨K,key,wm⟩ := legal i hi
    obtain ⟨tk,wt⟩ := wm.2 n nn
    rcases (key _).mp tk with ⟨j,ji,e⟩|⟨x,xf,e⟩
    · rw [mov _ _ nn ji (e ▸ wt)]
      exact (rm.2 _ (on.1 _ hi _ ji)).1
    · rw [lit _ _ nn xf (e ▸ wt)]
      exact fix _ xf
  have ay := (q.stock _).mpr ah
  have tm := (q.new.env _).mp (q.transport.2 _ ay).1
  have slot (n : V.obj) (nn : V.mem n V.omega) :
      V.app (V.app J a) n = V.app F (V.app a n) :=
    (map_at q.map (q.slots _ ay n _ _ (am.2 _ nn).2 (tm.2 _ nn).2)).symm
  refine ⟨_,tm,?_,?_,?_⟩
  · intro n j nn ji edge
    have orig := (sharp_actual_em_change_readback legal new change _ _ hi nn).1 _ edge
    rw [slot _ nn,mov _ _ nn ji orig,app _ (on.1 _ hi _ ji)]
  · intro n x nn xf edge
    obtain ⟨y,yf,orig,e⟩ := (sharp_actual_em_change_readback legal new change _ _ hi nn).2 _ edge
    rw [slot _ nn,lit _ _ nn yf orig,e]
  · obtain ⟨dom,get⟩ := read _ _ (codes.2 _ hi).1 ay
    dsimp only
    rw [app _ hi]
    rcases value with ⟨h,e⟩|⟨no,e⟩
    · rw [← map_at q.hull.choice.map e]
      exact .inl ⟨dom.mp h,get h⟩
    · exact .inr ⟨fun h => no (dom.mpr h),congrArg (V.app F) e⟩

theorem sharp_actual_em_register_transport
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J)
    (wo : sharpEMMinima V U O) (on : V.Ordinal N) (codes : V.Map Codes N G.C)
    (fix : V.sub Fix H) (fixed : ∀ x, V.mem x Fix → V.app F x = x)
    (dh : V.mem Default H)
    (legal : ∀ i, V.mem i N → ∃ K, sharpTermTaggedWord V K i Fix ∧ V.Map (V.app Words i) V.omega K)
    (run : SharpEMRegisterRun V N U Fix Codes Words P Plus Default Result) :
    ∃ O' P' Plus' B, sharpEMMinima V T O' ∧
      (∀ x y, V.mem x H → V.mem y H →
        (V.atPair O' (V.app F x) (V.app F y) ↔ V.atPair O x y)) ∧
      SharpEMChoice V D' T O' R' P' Plus' ∧
      SharpEMRegisterRun V N T Fix Codes Words P' Plus' (V.app F Default) B ∧
      ∀ i, V.mem i N → V.app B i = V.app F (V.app Result i) := by
  refine sharp_actual_em_register_change q wo on codes fix dh legal legal ?_ run
  intro i n _ _
  refine ⟨fun _ _ h => h,fun x xf h => ?_⟩
  rw [fixed _ xf]
  exact h

end IU13B2.Dyadic.InternalTree.Loom
