import SharpActualEMHull
import SharpActualEMCollapseRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 19000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}
  {H U T F A S E D I R W O Z : V.obj}

/-- Exactly the two properties used from the level order. -/
def sharpEMMinima (V : ZFCModel.{0}) (U O : V.obj) : Prop :=
  (∀ x y, V.mem x U → V.mem y U → V.atPair O x y → ¬ V.atPair O y x) ∧
  ∀ X, V.sub X U → (∃ x, V.mem x X) →
    ∃ x, V.mem x X ∧ ∀ y, V.mem y X → x = y ∨ V.atPair O x y

structure SharpEMChoice (V : ZFCModel.{0}) (D U O R B F : V.obj) : Prop where
  map : V.Map F B U
  dom : ∀ i, V.mem i B ↔ V.mem i D ∧ ∃ x, V.mem x U ∧ V.atPair R i x
  graph : ∀ i x, V.atPair F i x ↔ V.mem i B ∧ V.mem x U ∧ V.atPair R i x ∧
    ∀ y, V.mem y U → V.atPair R i y → x = y ∨ V.atPair O x y

/-- Take actual minima of a terminal table, its complement or a difference
row. The same order is used in all three selections. -/
theorem sharp_actual_em_choice (wo : sharpEMMinima V U O) (D R : V.obj) :
    ∃ B F, SharpEMChoice V D U O R B F := by
  obtain ⟨B,dom⟩ := V.cut D (push U (V.env R))
    (fun s => ∃ x, V.mem x (s 1) ∧ V.atPair (s 2) (s 0) x) (by int16410)
  change ∀ i, V.mem i B ↔ V.mem i D ∧ ∃ x, V.mem x U ∧ V.atPair R i x at dom
  obtain ⟨F,rel⟩ := V.relate B U (push R (push U (V.env O)))
    (fun s => V.atPair (s 2) (s 0) (s 1) ∧ ∀ y, V.mem y (s 3) →
      V.atPair (s 2) (s 0) y → s 1 = y ∨ V.atPair (s 4) (s 1) y) (by int16410)
  change V.Rel B U F (fun i x => V.atPair R i x ∧ ∀ y, V.mem y U →
    V.atPair R i y → x = y ∨ V.atPair O x y) at rel
  obtain ⟨fm,_⟩ := rel.map (fun i ib => by
    obtain ⟨X,rx⟩ := V.cut U (push R (V.env i))
      (fun s => V.atPair (s 1) (s 2) (s 0)) (by int16410)
    change ∀ x, V.mem x X ↔ V.mem x U ∧ V.atPair R i x at rx
    obtain ⟨_,z,zu,rz⟩ := (dom _).mp ib
    obtain ⟨x,xx,min⟩ := wo.2 X (fun _ h => ((rx _).mp h).1) ⟨z,(rx _).mpr ⟨zu,rz⟩⟩
    obtain ⟨xu,ex⟩ := (rx _).mp xx
    refine ⟨x,xu,⟨ex,fun y yu ey => min y ((rx _).mpr ⟨yu,ey⟩)⟩,?_⟩
    rintro y yu ⟨ey,m⟩
    rcases m x xu ex with e|o
    · exact e
    rcases min y ((rx _).mpr ⟨yu,ey⟩) with e|p
    · exact e.symm
    · exact (wo.1 x y xu yu p o).elim)
  refine ⟨B,F,fm,dom,fun i x => ?_⟩
  constructor
  · intro h
    obtain ⟨ib,xu⟩ := pair_domain fm h
    exact ⟨ib,xu,(rel.2 _ _ ib xu).mp h⟩
  · exact fun ⟨ib,xu,q⟩ => (rel.2 _ _ ib xu).mpr q

def sharpEMPairClosed (V : ZFCModel.{0}) (D F H : V.obj) : Prop :=
  ∀ x y, V.mem x H → V.mem y H → V.mem (V.ordered x y) D →
    V.mem (V.app F (V.ordered x y)) H

private def emPairGraph (V : ZFCModel.{0}) (D F H : V.obj) : Prop :=
  ∀ x y i z, V.mem x H → V.mem y H → i = V.ordered x y → V.mem i D →
    V.atPair F i z → V.mem z H

private theorem emPairGraph_iff (fm : V.Map F D U) (H : V.obj) :
    emPairGraph V D F H ↔ sharpEMPairClosed V D F H := by
  constructor
  · intro h x y xh yh di
    exact h _ _ _ _ xh yh rfl di (fm.2 _ di).2
  · rintro h x y i z xh yh rfl di iz
    rw [← map_at fm iz]
    exact h x y xh yh di

/-- Least joint closure under two row selectors and a binary selector.
All three graphs are internal and remain fixed throughout the intersection. -/
theorem sharp_actual_em_joint_hull {D' F' B J : V.obj}
    (seed : V.sub Z U) (fm : V.Map F D U) (fm' : V.Map F' D' U) (jm : V.Map J B U) :
    ∃ H, V.sub Z H ∧ V.sub H U ∧ sharpEMSelectorClosed V D F H ∧
      sharpEMSelectorClosed V D' F' H ∧ sharpEMPairClosed V B J H ∧
      ∀ K, V.sub Z K → sharpEMSelectorClosed V D F K →
        sharpEMSelectorClosed V D' F' K → sharpEMPairClosed V B J K → V.sub H K := by
  let w := push Z (push V.omega (push D (push F (push D' (push F' (push B (V.env J)))))))
  obtain ⟨H,cutH⟩ := V.cut U w (fun s => ∀ K, V.sub (s 1) K →
    sharpEMSelectorGraphClosed V (s 2) (s 3) (s 4) K →
    sharpEMSelectorGraphClosed V (s 2) (s 5) (s 6) K →
    emPairGraph V (s 7) (s 8) K → V.mem (s 0) K) (by
      apply ZFCModel.D.every
      apply ZFCModel.D.imp (ZFCModel.D.sub V 2 0)
      apply ZFCModel.D.imp (sharp_em_selector_graph_closed_def V 3 4 5 0)
      apply ZFCModel.D.imp (sharp_em_selector_graph_closed_def V 3 6 7 0)
      unfold emPairGraph
      int16410)
  change ∀ x, V.mem x H ↔ V.mem x U ∧ ∀ K, V.sub Z K →
    sharpEMSelectorGraphClosed V V.omega D F K →
    sharpEMSelectorGraphClosed V V.omega D' F' K → emPairGraph V B J K → V.mem x K at cutH
  have read (x : V.obj) : V.mem x H ↔ V.mem x U ∧ ∀ K, V.sub Z K →
      sharpEMSelectorClosed V D F K → sharpEMSelectorClosed V D' F' K →
      sharpEMPairClosed V B J K → V.mem x K :=
    (cutH x).trans (and_congr Iff.rfl (forall_congr' fun K => imp_congr Iff.rfl
      (imp_congr (sharp_em_selector_graph_closed_iff fm K)
        (imp_congr (sharp_em_selector_graph_closed_iff fm' K)
          (imp_congr (emPairGraph_iff jm K) Iff.rfl)))))
  have least (K : V.obj) (zk : V.sub Z K) (k : sharpEMSelectorClosed V D F K)
      (k' : sharpEMSelectorClosed V D' F' K) (p : sharpEMPairClosed V B J K) : V.sub H K :=
    fun x xh => ((read x).mp xh).2 K zk k k' p
  refine ⟨H,fun z zz => (read z).mpr ⟨seed z zz,fun _ zk _ _ _ => zk z zz⟩,
    fun x xh => ((read x).mp xh).1,?_,?_,?_,least⟩
  · intro c g gm nd
    exact (read _).mpr ⟨(fm.2 _ nd).1,fun K zk k k' p =>
      k c g (sharp_em_map_widen gm (least K zk k k' p)) nd⟩
  · intro c g gm nd
    exact (read _).mpr ⟨(fm'.2 _ nd).1,fun K zk k k' p =>
      k' c g (sharp_em_map_widen gm (least K zk k k' p)) nd⟩
  · intro x y xh yh nd
    exact (read _).mpr ⟨(jm.2 _ nd).1,fun K zk k k' p =>
      p x y (least K zk k k' p _ xh) (least K zk k k' p _ yh) nd⟩

/-- The auxiliary binary selector is the least point in the symmetric
difference. It gives extensionality on the restricted membership relation. -/
theorem sharp_actual_em_extensor (tr : V.isTrans U) (wo : sharpEMMinima V U O) :
    ∃ B J, V.Map J B U ∧ ∀ x y, V.mem x U → V.mem y U → x ≠ y →
      V.mem (V.ordered x y) B ∧
      let z := V.app J (V.ordered x y)
      ((V.mem z x ∧ ¬ V.mem z y) ∨ (V.mem z y ∧ ¬ V.mem z x)) ∧
        ∀ u, ((V.mem u x ∧ ¬ V.mem u y) ∨ (V.mem u y ∧ ¬ V.mem u x)) →
          z = u ∨ V.atPair O z u := by
  obtain ⟨P,prod⟩ := V.cartesian U U
  obtain ⟨L,rel⟩ := V.relate P U (V.env U)
    (fun s => ∃ x y, s 0 = V.ordered x y ∧
      ((V.mem (s 1) x ∧ ¬ V.mem (s 1) y) ∨ (V.mem (s 1) y ∧ ¬ V.mem (s 1) x))) (by int16410)
  obtain ⟨B,J,ch⟩ := sharp_actual_em_choice wo P L
  refine ⟨B,J,ch.map,?_⟩
  intro x y xu yu ne
  let p := V.ordered x y
  let diff (z : V.obj) := (V.mem z x ∧ ¬ V.mem z y) ∨ (V.mem z y ∧ ¬ V.mem z x)
  have inside (z : V.obj) (h : diff z) : V.mem z U :=
    h.elim (fun l => tr _ xu _ l.1) (fun r => tr _ yu _ r.1)
  have pp := (prod p).mpr ⟨x,y,xu,yu,rfl⟩
  have witness : ∃ z, diff z := by
    apply Classical.byContradiction
    intro no
    apply ne
    exact V.laws.ext _ _ (fun z => ⟨fun zx => Classical.byContradiction fun zy =>
      no ⟨z,.inl ⟨zx,zy⟩⟩,fun zy => Classical.byContradiction fun zx => no ⟨z,.inr ⟨zy,zx⟩⟩⟩)
  have edge (z : V.obj) (h : diff z) := (rel.2 p z pp (inside z h)).mpr ⟨x,y,rfl,h⟩
  obtain ⟨z,hz⟩ := witness
  have pb := (ch.dom p).mpr ⟨pp,z,inside _ hz,edge _ hz⟩
  obtain ⟨_,ju,jl,min⟩ := (ch.graph _ _).mp (ch.map.2 _ pb).2
  obtain ⟨u,v,eq,d⟩ := (rel.2 p _ pp ju).mp jl
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  exact ⟨pb,d,fun a h => min a (inside _ h) (edge _ h)⟩

structure SharpEMLocalHull (G : SharpEMDecoder V)
    (U O Z D S R H P Plus : V.obj) : Prop where
  seed : V.sub Z H
  inside : V.sub H U
  choice : SharpEMChoice V D U O R P Plus
  closed : sharpEMSelectorClosed V P Plus H
  counter : sharpEMReflectFalse G H U S
  separate : ∀ x y, V.mem x H → V.mem y H → x ≠ y →
    ∃ z, V.mem z H ∧ ((V.mem z x ∧ ¬ V.mem z y) ∨ (V.mem z y ∧ ¬ V.mem z x))
  least : ∃ Neg N Minus B J, V.Rel D U Neg (fun i x => ¬ V.atPair R i x) ∧
    SharpEMChoice V D U O Neg N Minus ∧ sharpEMSelectorClosed V N Minus H ∧
    V.Map J B U ∧ sharpEMPairClosed V B J H ∧
    (∀ x y, V.mem x U → V.mem y U → x ≠ y →
      V.mem (V.ordered x y) B ∧
      let z := V.app J (V.ordered x y)
      ((V.mem z x ∧ ¬ V.mem z y) ∨ (V.mem z y ∧ ¬ V.mem z x)) ∧
        ∀ u, ((V.mem u x ∧ ¬ V.mem u y) ∨ (V.mem u y ∧ ¬ V.mem u x)) →
          z = u ∨ V.atPair O z u) ∧
    ∀ K, V.sub Z K → sharpEMSelectorClosed V P Plus K →
      sharpEMSelectorClosed V N Minus K → sharpEMPairClosed V B J K → V.sub H K

theorem sharp_actual_em_local_hull (old : SharpEMReads G U A E D I S R W)
    (tr : V.isTrans U) (wo : sharpEMMinima V U O) (seed : V.sub Z U) :
    ∃ H P Plus, SharpEMLocalHull G U O Z D S R H P Plus := by
  obtain ⟨P,Plus,pos⟩ := sharp_actual_em_choice wo D R
  obtain ⟨Neg,neg⟩ := V.relate D U (V.env R)
    (fun s => ¬ V.atPair (s 2) (s 0) (s 1)) (by int16410)
  change V.Rel D U Neg (fun i x => ¬ V.atPair R i x) at neg
  obtain ⟨N,Minus,mis⟩ := sharp_actual_em_choice wo D Neg
  obtain ⟨B,J,jm,sep⟩ := sharp_actual_em_extensor tr wo
  obtain ⟨H,zh,hu,cl,cn,cj,least⟩ := sharp_actual_em_joint_hull seed pos.map mis.map jm
  refine ⟨H,P,Plus,zh,hu,pos,cl,?_,?_,Neg,N,Minus,B,J,neg,mis,cn,jm,cj,sep,least⟩
  · rintro c g cc gm ⟨x,xu,no⟩
    have gu := sharp_em_map_widen gm hu
    let i := V.ordered c g
    have di := (old.nodes i).mpr ⟨c,g,cc,(old.env _).mpr gu,rfl⟩
    have nx := (neg.2 i x di xu).mpr (fun h => no ((old.inst c g x cc gu xu).mp h))
    have ni := (mis.dom i).mpr ⟨di,x,xu,nx⟩
    obtain ⟨_,yu,ny,_⟩ := (mis.graph i _).mp (mis.map.2 i ni).2
    exact ⟨_,cn c g gm ni,fun h => (neg.2 i _ di yu).mp ny ((old.inst _ _ _ cc gu yu).mpr h)⟩
  · intro x y xh yh ne
    obtain ⟨b,d,_⟩ := sep x y (hu _ xh) (hu _ yh) ne
    exact ⟨_,cj x y xh yh b,d⟩

/-- The selected positive value is the actual least pushed truth witness. -/
theorem sharp_actual_em_selected_inst {P Plus : V.obj}
    (old : SharpEMReads G U A E D I S R W)
    (h : SharpEMLocalHull G U O Z D S R H P Plus)
    {c g : V.obj} (cc : V.mem c G.C) (gm : V.Map g V.omega H)
    (ex : ∃ x, V.mem x U ∧ sharpEMInst V U S c g x) :
    let i := V.ordered c g
    let x := V.app Plus i
    V.mem i P ∧ V.mem x H ∧ sharpEMInst V U S c g x ∧
      ∀ y, V.mem y U → sharpEMInst V U S c g y → x = y ∨ V.atPair O x y := by
  have gu := sharp_em_map_widen gm h.inside
  obtain ⟨x,xu,yes⟩ := ex
  have di := (old.nodes _).mpr ⟨c,g,cc,(old.env _).mpr gu,rfl⟩
  have pi := (h.choice.dom _).mpr ⟨di,x,xu,(old.inst _ _ _ cc gu xu).mpr yes⟩
  obtain ⟨_,au,ra,min⟩ := (h.choice.graph _ _).mp (h.choice.map.2 _ pi).2
  exact ⟨pi,h.closed c g gm pi,(old.inst _ _ _ cc gu au).mp ra,
    fun y yu q => min _ yu ((old.inst _ _ _ cc gu yu).mpr q)⟩

end IU13B2.Dyadic.InternalTree.Loom
