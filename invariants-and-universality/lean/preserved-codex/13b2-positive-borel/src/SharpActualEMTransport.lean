import SharpActualEMRealizedCollapse
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}
  {U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J : V.obj}

theorem sharp_actual_em_ordinal_image
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J)
    {x : V.obj} (xh : V.mem x H) (ox : V.Ordinal x) : V.Ordinal (V.app F x) := by
  have pre {u a : V.obj} (uh : V.mem u H) (au : V.mem a (V.app F u)) :
      ∃ b, V.mem b H ∧ V.mem b u ∧ V.app F b = a := by
    obtain ⟨b,bh,rfl⟩ := q.onto a (q.trans _ (q.map.2 _ uh).1 _ au)
    exact ⟨b,bh,(q.atomic _ _ bh uh).mp au,rfl⟩
  have trans (u : V.obj) (uh : V.mem u H) (ut : V.isTrans u) : V.isTrans (V.app F u) := by
    intro a au b ba
    obtain ⟨v,vh,vu,rfl⟩ := pre uh au
    obtain ⟨w,wh,wv,rfl⟩ := pre vh ba
    exact (q.atomic _ _ wh uh).mpr (ut _ vu _ wv)
  refine ⟨trans _ xh ox.1,?_,?_⟩
  · intro a ax
    obtain ⟨v,vh,vx,rfl⟩ := pre xh ax
    exact trans _ vh (ox.2.1 _ vx)
  · intro a b ax bx
    obtain ⟨v,vh,vx,rfl⟩ := pre xh ax
    obtain ⟨w,wh,wx,rfl⟩ := pre xh bx
    rcases ox.2.2 _ _ vx wx with e|p|p
    · exact .inl (congrArg (V.app F) e)
    · exact .inr (.inl ((q.atomic _ _ vh wh).mpr p))
    · exact .inr (.inr ((q.atomic _ _ wh vh).mpr p))

/-- The old support is sent to an actual internal increasing sequence
of ordinals in the same collapse, strictly above the fixed bound. -/
theorem sharp_actual_em_descend_labels
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J)
    {B Move : V.obj} (mm : V.Map Move B Z) (gz : V.mem γ Z)
    (ord : ∀ i, V.mem i B → V.Ordinal (V.app Move i))
    (high : ∀ i, V.mem i B → V.mem γ (V.app Move i))
    (inc : ∀ i j, V.mem i B → V.mem j B → V.mem i j → V.mem (V.app Move i) (V.app Move j)) :
    ∃ N, V.Map N B T ∧
      (∀ i, V.mem i B → V.app N i = V.app F (V.app Move i) ∧
        V.Ordinal (V.app N i) ∧ V.mem γ (V.app N i)) ∧
      ∀ i j, V.mem i B → V.mem j B → V.mem i j → V.mem (V.app N i) (V.app N j) := by
  have mh (i : V.obj) (ib : V.mem i B) := q.hull.seed _ (mm.2 _ ib).1
  obtain ⟨N,r⟩ := V.relate B T (push Move (V.env F))
    (fun s => ∃ x, V.atPair (s 2) (s 0) x ∧ V.atPair (s 3) x (s 1)) (by int16410)
  change V.Rel B T N (fun i y => ∃ x, V.atPair Move i x ∧ V.atPair F x y) at r
  have row (i : V.obj) (ib : V.mem i B) :
      V.atPair N i (V.app F (V.app Move i)) :=
    (r.2 _ _ ib (q.map.2 _ (mh i ib)).1).mpr ⟨_,(mm.2 _ ib).2,(q.map.2 _ (mh i ib)).2⟩
  obtain ⟨nm,_⟩ := r.map (fun i ib => by
    exact ⟨_,(q.map.2 _ (mh i ib)).1,⟨_,(mm.2 _ ib).2,(q.map.2 _ (mh i ib)).2⟩,
      fun y _ ⟨x,ix,xy⟩ => (map_at q.map xy).symm.trans (congrArg (V.app F) (map_at mm ix).symm)⟩)
  refine ⟨N,nm,?_,?_⟩
  · intro i ib
    have eq := map_at nm (row _ ib)
    rw [eq]
    have hi := (q.atomic _ _ (q.hull.seed _ gz) (mh i ib)).mpr (high _ ib)
    rw [q.bound] at hi
    exact ⟨rfl,sharp_actual_em_ordinal_image q (mh i ib) (ord i ib),hi⟩
  · intro i j ib jb ij
    rw [map_at nm (row _ ib),map_at nm (row _ jb)]
    exact (q.atomic _ _ (mh i ib) (mh j jb)).mpr (inc _ _ ib jb ij)

/-- The old selector is literally transported to the minimum of the
corresponding row in the image order. This does not identify the image
order with a separately generated order on T. -/
theorem sharp_actual_em_descend_selector
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J)
    (wo : sharpEMMinima V U O) :
    ∃ O', sharpEMMinima V T O' ∧
      (∀ x y, V.mem x H → V.mem y H →
        (V.atPair O' (V.app F x) (V.app F y) ↔ V.atPair O x y)) ∧
      ∀ c g, V.mem c G.C → V.mem g Y →
        let i := V.ordered c g
        let j := V.ordered c (V.app J g)
        (V.mem i P ↔ ∃ t, V.mem t T ∧ V.atPair R' j t) ∧
        (V.mem i P →
          let x := V.app Plus i
          V.mem x H ∧ V.atPair R' j (V.app F x) ∧
            ∀ t, V.mem t T → V.atPair R' j t → V.app F x = t ∨ V.atPair O' (V.app F x) t) := by
  obtain ⟨O',r⟩ := V.relate T T (push F (V.env O))
    (fun s => ∃ x y, V.atPair (s 2) x (s 0) ∧ V.atPair (s 2) y (s 1) ∧ V.atPair (s 3) x y)
    (by int16410)
  change V.Rel T T O' (fun u v => ∃ x y, V.atPair F x u ∧ V.atPair F y v ∧ V.atPair O x y) at r
  have order (x y : V.obj) (xh : V.mem x H) (yh : V.mem y H) :
      V.atPair O' (V.app F x) (V.app F y) ↔ V.atPair O x y := by
    rw [r.2 _ _ (q.map.2 _ xh).1 (q.map.2 _ yh).1]
    constructor
    · rintro ⟨a,b,ax,by',ab⟩
      have ea := q.inj _ _ (pair_domain q.map ax).1 xh (map_at q.map ax)
      have eb := q.inj _ _ (pair_domain q.map by').1 yh (map_at q.map by')
      exact ea ▸ eb ▸ ab
    · exact fun h => ⟨x,y,(q.map.2 _ xh).2,(q.map.2 _ yh).2,h⟩
  refine ⟨O',⟨?_,?_⟩,order,?_⟩
  · intro a b at' bt ab ba
    obtain ⟨x,xh,rfl⟩ := q.onto _ at'
    obtain ⟨y,yh,rfl⟩ := q.onto _ bt
    exact wo.1 x y (q.hull.inside _ xh) (q.hull.inside _ yh)
      ((order x y xh yh).mp ab) ((order y x yh xh).mp ba)
  · rintro X xt ⟨z,zx⟩
    obtain ⟨B,cut⟩ := V.cut H (push F (V.env X))
      (fun s => ∃ t, V.atPair (s 1) (s 0) t ∧ V.mem t (s 2)) (by int16410)
    change ∀ x, V.mem x B ↔ V.mem x H ∧ ∃ t, V.atPair F x t ∧ V.mem t X at cut
    obtain ⟨a,ah,rfl⟩ := q.onto _ (xt _ zx)
    obtain ⟨x,xb,m⟩ := wo.2 B (fun _ h => q.hull.inside _ ((cut _).mp h).1)
      ⟨a,(cut _).mpr ⟨ah,_,(q.map.2 _ ah).2,zx⟩⟩
    obtain ⟨xh,t,xft,tx⟩ := (cut _).mp xb
    refine ⟨V.app F x,(map_at q.map xft).symm ▸ tx,?_⟩
    intro y yx
    obtain ⟨u,uh,rfl⟩ := q.onto _ (xt _ yx)
    rcases m u ((cut _).mpr ⟨uh,_,(q.map.2 _ uh).2,yx⟩) with e|p
    · exact .inl (congrArg (V.app F) e)
    · exact .inr ((order x u xh uh).mpr p)
  · intro c g cc gy
    have gm := (q.stock _).mp gy
    have gu := sharp_em_map_widen gm q.hull.inside
    let i := V.ordered c g
    let j := V.ordered c (V.app J g)
    have di := (q.old.nodes i).mpr ⟨c,g,cc,(q.old.env _).mpr gu,rfl⟩
    have read (ip : V.mem i P) : V.mem (V.app Plus i) H ∧ V.atPair R' j (V.app F (V.app Plus i)) := by
      have xh := q.hull.closed c g gm ip
      have r₀ := (q.hull.choice.graph _ _).mp (q.hull.choice.map.2 i ip).2
      exact ⟨xh,(q.pushed _ _ _ cc gy xh).mp r₀.2.2.1⟩
    refine ⟨⟨fun ip => ⟨_,(q.map.2 _ (read ip).1).1,(read ip).2⟩,?_⟩,?_⟩
    · rintro ⟨t,tt,jt⟩
      obtain ⟨x,xh,rfl⟩ := q.onto _ tt
      exact (q.hull.choice.dom i).mpr
        ⟨di,x,q.hull.inside _ xh,(q.pushed _ _ _ cc gy xh).mpr jt⟩
    · intro ip
      refine ⟨(read ip).1,(read ip).2,?_⟩
      intro t tt jt
      obtain ⟨x,xh,rfl⟩ := q.onto _ tt
      have min := ((q.hull.choice.graph _ _).mp (q.hull.choice.map.2 i ip).2).2.2.2
      rcases min x (q.hull.inside _ xh) ((q.pushed _ _ _ cc gy xh).mpr jt) with e|p
      · exact .inl (congrArg (V.app F) e)
      · exact .inr ((order _ _ (read ip).1 xh).mpr p)

end IU13B2.Dyadic.InternalTree.Loom
