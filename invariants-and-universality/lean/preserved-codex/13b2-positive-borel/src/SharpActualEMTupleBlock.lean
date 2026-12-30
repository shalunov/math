import SharpActualEMBoundedInput
import SharpActualEMTupleStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {P : V.obj → Prop}
  {γ i n k δ b u L M R X Y Z : V.obj}

private theorem blockAbove (ord : ∀ j, P j → V.Ordinal j ∧ V.mem γ j)
    (blocks : longBlocks V P) {d a : V.obj} (od : V.Ordinal d) (oa : V.Ordinal a) :
    ∃ f D z, V.Map f (V.succ d) D ∧ V.Ordinal z ∧ V.mem a z ∧
      (∀ h, V.mem h d → P (V.app f h) ∧ V.mem a (V.app f h) ∧ V.mem (V.app f h) z) ∧
      ∀ h j, V.mem h d → V.mem j d → V.mem h j → V.mem (V.app f h) (V.app f j) := by
  obtain ⟨f,D,fm,above,inc⟩ := blocks (V.succ d) a (sharp_em_succ_ordinal od) oa
  have end' : V.mem d (V.succ d) := (V.mem_succ _ _).mpr (.inr rfl)
  have up (h : V.obj) (hd : V.mem h d) : V.mem h (V.succ d) := (V.mem_succ _ _).mpr (.inl hd)
  obtain ⟨pz,az⟩ := above _ end'
  refine ⟨f,D,V.app f d,fm,(ord _ pz).1,az,fun h hd => ?_,
    fun _ _ h j => inc _ _ (up _ h) (up _ j)⟩
  obtain ⟨ph,ah⟩ := above _ (up _ hd)
  exact ⟨ph,ah,inc _ _ (up _ hd) end' hd⟩

private def blockEntry (V : ZFCModel.{0}) (L M R k r h y : V.obj) : Prop :=
  (V.mem h k → V.atPair L h y) ∧ (h = k → V.atPair M r y) ∧
    (¬ V.mem h k → ¬ h = k → V.atPair R h y)

/-- Both the individual rows and their enumeration are internal graphs.
The defining relation names the three given maps, without a class parameter. -/
private theorem blockRows (lm : V.Map L (V.succ n) X) (mm : V.Map M (V.succ δ) Y)
    (rm : V.Map R (V.succ n) Z) (k : V.obj)
    (lu : ∀ h, V.mem h n → V.mem (V.app L h) u)
    (mu : ∀ r, V.mem r δ → V.mem (V.app M r) u)
    (ru : ∀ h, V.mem h n → V.mem (V.app R h) u) :
    ∃ F D, V.Map F δ D ∧ ∀ r, V.mem r δ → V.Map (V.app F r) n u ∧
      ∀ h, V.mem h n → (V.mem h k → V.app (V.app F r) h = V.app L h) ∧
        (h = k → V.app (V.app F r) h = V.app M r) ∧
        (¬ V.mem h k → h ≠ k → V.app (V.app F r) h = V.app R h) := by
  obtain ⟨D,stock⟩ := V.map_space n u
  let row (r w : V.obj) := ∀ h y, V.mem h n → V.atPair w h y → blockEntry V L M R k r h y
  obtain ⟨F,rel⟩ := V.relate δ D (push L (push M (push R (push k (V.env n)))))
    (fun s => ∀ h y, V.mem h (s 6) → V.atPair (s 1) h y →
      blockEntry V (s 2) (s 3) (s 4) (s 5) (s 0) h y)
    (by unfold blockEntry; int16410)
  change V.Rel δ D F row at rel
  obtain ⟨fm,read⟩ := rel.map (fun r rd => by
    obtain ⟨w,graph⟩ := V.relate n u (push L (push M (push R (push k (V.env r)))))
      (fun s => blockEntry V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1))
      (by unfold blockEntry; int16410)
    change V.Rel n u w (blockEntry V L M R k r) at graph
    have total (h : V.obj) (hn : V.mem h n) :
        ∃ y, V.mem y u ∧ blockEntry V L M R k r h y ∧
          ∀ z, V.mem z u → blockEntry V L M R k r h z → z = y := by
      have hn' : V.mem h (V.succ n) := (V.mem_succ _ _).mpr (.inl hn)
      by_cases hk : V.mem h k
      · have ne : h ≠ k := fun e => not_self V k (e ▸ hk)
        exact ⟨_,lu h hn,⟨fun _ => (lm.2 _ hn').2,fun e => (ne e).elim,
          fun no => (no hk).elim⟩,fun _ _ g => (map_at lm (g.1 hk)).symm⟩
      by_cases eq : h = k
      · have rd' : V.mem r (V.succ δ) := (V.mem_succ _ _).mpr (.inl rd)
        exact ⟨_,mu r rd,⟨fun yes => (hk yes).elim,fun _ => (mm.2 _ rd').2,
          fun _ no => (no eq).elim⟩,fun _ _ g => (map_at mm (g.2.1 eq)).symm⟩
      exact ⟨_,ru h hn,⟨fun yes => (hk yes).elim,fun e => (eq e).elim,
        fun _ _ => (rm.2 _ hn').2⟩,fun _ _ g => (map_at rm (g.2.2 hk eq)).symm⟩
    obtain ⟨wm,atw⟩ := graph.map total
    refine ⟨w,(stock _).mpr wm,fun h y hn hy => ?_,fun v vd vr => ?_⟩
    · rw [← map_at wm hy]
      exact atw h hn
    · have vm := (stock _).mp vd
      have agree (h : V.obj) (hn : V.mem h n) : V.app v h = V.app w h :=
        (map_at wm ((graph.2 _ _ hn (vm.2 _ hn).1).mpr (vr _ _ hn (vm.2 _ hn).2))).symm
      apply V.laws.ext
      intro p
      constructor
      · intro pv
        obtain ⟨h,hn,rfl⟩ := vm.1 _ pv
        rw [agree _ hn]
        exact (wm.2 _ hn).2
      · intro pw
        obtain ⟨h,hn,rfl⟩ := wm.1 _ pw
        rw [← agree _ hn]
        exact (vm.2 _ hn).2)
  refine ⟨F,D,fm,fun r rd => ?_⟩
  have wm := (stock _).mp (fm.2 _ rd).1
  refine ⟨wm,fun h hn => ?_⟩
  obtain ⟨left,mid,right⟩ := read _ rd _ _ hn (wm.2 _ hn).2
  exact ⟨fun hk => (map_at lm (left hk)).symm,fun eq => (map_at mm (mid eq)).symm,
    fun hk ne => (map_at rm (right hk ne)).symm⟩

/-- A block of any internal ordinal length moving exactly the k-th coordinate.
The endpoint of each auxiliary block bounds its entries even for empty blocks. -/
theorem sharp_actual_em_tuple_block (ord : ∀ j, P j → V.Ordinal j ∧ V.mem γ j)
    (blocks : longBlocks V P) (pi : P i) (on' : V.Ordinal n) (kn : V.mem k n)
    (oδ : V.Ordinal δ) (ob : V.Ordinal b) :
    ∃ u F D, V.Ordinal u ∧ V.mem b u ∧ V.mem i u ∧ V.Map F δ D ∧
      (∀ r, V.mem r δ → sharpEMFrameLater V u (fun j => P j ∧ V.mem j u) i n (V.app F r) ∧
        ∀ h, V.mem h n → V.mem i (V.app (V.app F r) h) ∧ V.mem b (V.app (V.app F r) h)) ∧
      ∀ r t, V.mem r δ → V.mem t δ → V.mem r t →
        V.mem (V.app (V.app F r) k) (V.app (V.app F t) k) ∧
        ∀ h, V.mem h n → h ≠ k → V.app (V.app F r) h = V.app (V.app F t) h := by
  have oi := (ord _ pi).1
  have bound : ∃ a, V.Ordinal a ∧ ∀ z, V.Ordinal z → V.mem a z → V.mem i z ∧ V.mem b z := by
    rcases sharp_actual_em_receiver_compare oi ob with eq|lt|gt
    · exact ⟨i,oi,fun _ _ m => ⟨m,eq ▸ m⟩⟩
    · exact ⟨b,ob,fun _ oz m => ⟨oz.1 _ m _ lt,m⟩⟩
    · exact ⟨i,oi,fun _ oz m => ⟨m,oz.1 _ m _ gt⟩⟩
  obtain ⟨a,oa,high⟩ := bound
  have ok := ord_mem on' kn
  obtain ⟨L,_,l,lm,ol,al,low,linc⟩ := blockAbove ord blocks on' oa
  obtain ⟨M,_,m,mm,om,lm',mid,minc⟩ := blockAbove ord blocks oδ ol
  obtain ⟨R,_,u,rm,ou,mu,top,rinc⟩ := blockAbove ord blocks on' om
  have lu := ou.1 _ mu _ lm'
  obtain ⟨iu,bu⟩ := high _ ou (ou.1 _ lu _ al)
  obtain ⟨F,D,fm,rows⟩ := blockRows lm mm rm k
    (fun h hn => ou.1 _ lu _ (low h hn).2.2)
    (fun r rd => ou.1 _ mu _ (mid r rd).2.2)
    (fun j jn => (top j jn).2.2)
  refine ⟨u,F,D,ou,bu,iu,fm,fun r rd => ?_,fun r t rd td rt => ?_⟩
  · obtain ⟨wm,read⟩ := rows _ rd
    have above (h : V.obj) (hn : V.mem h n) :
        P (V.app (V.app F r) h) ∧ V.mem a (V.app (V.app F r) h) := by
      by_cases hk : V.mem h k
      · rw [(read _ hn).1 hk]
        exact ⟨(low h hn).1,(low h hn).2.1⟩
      by_cases eq : h = k
      · rw [(read _ hn).2.1 eq]
        obtain ⟨p,z,_⟩ := mid _ rd
        exact ⟨p,(ord _ p).1.1 _ z _ al⟩
      rw [(read _ hn).2.2 hk eq]
      obtain ⟨p,z,_⟩ := top _ hn
      exact ⟨p,(ord _ p).1.1 _ z _ (om.1 _ lm' _ al)⟩
    have high' (h : V.obj) (hn : V.mem h n) :=
      high _ (ord _ (above h hn).1).1 (above h hn).2
    refine ⟨⟨wm,fun h hn => ⟨⟨(above _ hn).1,(wm.2 _ hn).1⟩,
      fun e => not_self V i (oi.1 _ e _ (high' _ hn).1)⟩,?_⟩,high'⟩
    intro h j hn jn hj
    by_cases jk : V.mem j k
    · rw [(read _ hn).1 (ok.1 _ jk _ hj),(read _ jn).1 jk]
      exact linc _ _ hn jn hj
    by_cases eq : j = k
    · rw [(read _ hn).1 (show V.mem h k from eq ▸ hj),(read _ jn).2.1 eq]
      exact (ord _ (mid _ rd).1).1.1 _ (mid _ rd).2.1 _ (low _ hn).2.2
    rw [(read _ jn).2.2 jk eq]
    have ordR := (ord _ (top _ jn).1).1
    have mR := (top _ jn).2.1
    by_cases hk : V.mem h k
    · rw [(read _ hn).1 hk]
      exact ordR.1 _ mR _ (om.1 _ lm' _ (low _ hn).2.2)
    by_cases e : h = k
    · rw [(read _ hn).2.1 e]
      exact ordR.1 _ mR _ (mid _ rd).2.2
    rw [(read _ hn).2.2 hk e]
    exact rinc _ _ hn jn hj
  · have sr := (rows _ rd).2
    have st := (rows _ td).2
    constructor
    · rw [(sr _ kn).2.1 rfl,(st _ kn).2.1 rfl]
      exact minc _ _ rd td rt
    intro h hn ne
    by_cases hk : V.mem h k
    · exact ((sr _ hn).1 hk).trans ((st _ hn).1 hk).symm
    exact ((sr _ hn).2.2 hk ne).trans ((st _ hn).2.2 hk ne).symm

end IU13B2.Dyadic.InternalTree.Loom
