import SharpActualEMRegisterCollapse
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}
  {U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J : V.obj}
  {N Codes Words WordStock Default : V.obj}

/-- Recoding uses exactly the image of the seed. -/
theorem sharp_actual_em_recode_seed
    (on : V.Ordinal N) (words : V.Map Words N WordStock)
    (legal : ∀ i, V.mem i N → ∃ K, sharpTermTaggedWord V K i Z ∧ V.Map (V.app Words i) V.omega K)
    (zh : V.sub Z H) (fm : V.Map F H T) :
    ∃ Z' Words' WordStock', V.sub Z' T ∧
      (∀ y, V.mem y Z' ↔ ∃ x, V.mem x Z ∧ V.app F x = y) ∧
      V.Map Words' N WordStock' ∧
      (∀ i, V.mem i N → ∃ K, sharpTermTaggedWord V K i Z' ∧ V.Map (V.app Words' i) V.omega K) ∧
      sharpEMOperandChange V N Z F Words Words' := by
  obtain ⟨Z',r⟩ := V.cut T (push Z (V.env F))
    (fun s => ∃ x, V.mem x (s 1) ∧ V.atPair (s 2) x (s 0)) (by int16410)
  change ∀ y, V.mem y Z' ↔ V.mem y T ∧ ∃ x, V.mem x Z ∧ V.atPair F x y at r
  have image (y : V.obj) : V.mem y Z' ↔ ∃ x, V.mem x Z ∧ V.app F x = y := by
    rw [r]
    refine ⟨fun ⟨_,x,xz,e⟩ => ⟨x,xz,map_at fm e⟩,?_⟩
    rintro ⟨x,xz,rfl⟩
    exact ⟨(fm.2 _ (zh _ xz)).1,x,xz,(fm.2 _ (zh _ xz)).2⟩
  obtain ⟨Words',S',wm,new,change⟩ := sharp_actual_em_recode_words on words legal zh fm
  refine ⟨Z',Words',S',fun y h => ((r _).mp h).1,image,wm,?_,change⟩
  intro i hi
  obtain ⟨K,key⟩ := sharp_actual_em_register_alphabet V i Z'
  obtain ⟨_,_,tm⟩ := new i hi
  refine ⟨K,key,tm.1,fun n nn => ⟨(key _).mpr ?_,(tm.2 n nn).2⟩⟩
  obtain ⟨_,src,sm⟩ := legal _ hi
  obtain ⟨tk,wt⟩ := sm.2 _ nn
  rcases (src _).mp tk with ⟨j,ji,e⟩|⟨x,xz,e⟩
  · exact .inl ⟨j,ji,map_at tm ((change _ _ hi nn).1 _ ji (e ▸ wt))⟩
  · exact .inr ⟨_,(image _).mpr ⟨x,xz,rfl⟩,map_at tm ((change _ _ hi nn).2 _ xz (e ▸ wt))⟩

/-- Both evaluations have the staged history, independent selector and
actual tape. The source parameter Z may include the whole moving block. -/
def sharpEMRegisterImages (G : SharpEMDecoder V)
    (U O H F Z P Plus T D' R' N Codes Words Default : V.obj) : Prop :=
  ∃ Z' Words' WordStock' O' P' Plus' L X L' X', V.sub Z' T ∧
    (∀ y, V.mem y Z' ↔ ∃ x, V.mem x Z ∧ V.app F x = y) ∧
    V.Map Words' N WordStock' ∧
    (∀ i, V.mem i N → ∃ K, sharpTermTaggedWord V K i Z' ∧ V.Map (V.app Words' i) V.omega K) ∧
    sharpEMOperandChange V N Z F Words Words' ∧ V.Map Codes N G.C ∧
    sharpEMMinima V T O' ∧
    (∀ x y, V.mem x H → V.mem y H →
      (V.atPair O' (V.app F x) (V.app F y) ↔ V.atPair O x y)) ∧
    SharpEMChoice V D' T O' R' P' Plus' ∧
    sharpEMRegisterHistory V N U Z Codes Words P Plus Default L X ∧
    sharpEMRegisterHistory V N T Z' Codes Words' P' Plus' (V.app F Default) L' X' ∧
    V.Map X N H ∧
    (∀ i, V.mem i N → V.app X' i = V.app F (V.app X i)) ∧
    (∀ i j, V.mem i N → V.mem j N →
      (V.app X' i = V.app X' j ↔ V.app X i = V.app X j) ∧
      (V.mem (V.app X' i) (V.app X' j) ↔ V.mem (V.app X i) (V.app X j)))

theorem sharp_actual_em_register_moves
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J)
    (wo : sharpEMMinima V U O) (on : V.Ordinal N) (codes : V.Map Codes N G.C)
    (words : V.Map Words N WordStock) (dz : V.mem Default Z)
    (legal : ∀ i, V.mem i N → ∃ K, sharpTermTaggedWord V K i Z ∧ V.Map (V.app Words i) V.omega K) :
    sharpEMRegisterImages G U O H F Z P Plus T D' R' N Codes Words Default := by
  obtain ⟨Z',Words',Stock',zt,image,wm,new,change⟩ :=
    sharp_actual_em_recode_seed on words legal q.hull.seed q.map
  have zu : V.sub Z U := fun x xz => q.hull.inside _ (q.hull.seed _ xz)
  obtain ⟨L,X,h,r,run⟩ := sharp_actual_em_register_run on codes words zu legal q.hull.choice.map (zu _ dz)
  obtain ⟨O',P',Plus',B,wo',agree,choice,brun,app⟩ :=
    sharp_actual_em_register_change q wo on codes q.hull.seed (q.hull.seed _ dz) legal new change run
  obtain ⟨L',X',h',r',run'⟩ := sharp_actual_em_register_run on codes wm zt new choice.map
    (q.map.2 _ (q.hull.seed _ dz)).1
  have common := sharp_actual_em_common_registers q.new q.new choice choice
    (fun _ _ _ _ => Iff.rfl) run' brun on (fun _ h => h) (fun _ h => h)
    (fun i hi => ⟨(codes.2 _ hi).1,rfl⟩) (fun _ _ => rfl) new
  have xh := sharp_actual_em_register_closed run on q.hull.seed (q.hull.seed _ dz) legal
    q.hull.choice.map q.hull.closed
  have eq (i : V.obj) (hi : V.mem i N) := (common i hi).trans (app i hi)
  refine ⟨Z',Words',Stock',O',P',Plus',L,X,L',X',zt,image,wm,new,change,codes,wo',agree,choice,
    ⟨h,r,run⟩,⟨h',r',run'⟩,xh,eq,?_⟩
  intro i j hi hj
  rw [eq i hi,eq j hj]
  exact ⟨⟨q.inj _ _ (xh.2 _ hi).1 (xh.2 _ hj).1,congrArg (V.app F)⟩,
    q.atomic _ _ (xh.2 _ hi).1 (xh.2 _ hj).1⟩
end IU13B2.Dyadic.InternalTree.Loom
