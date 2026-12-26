import Points621
open IU16410
namespace IU621
universe u

def TwinTest (M : Sets.{u}) (v F i x y : M.obj) : Prop :=
  ∃ R, M.atPair F i R ∧ (M.atPair R x y ∨
    ∃ b a, Flip M v y b ∧ Flip M v x a ∧ M.atPair R b a)

variable {M : Sets.{u}} {x y z a b v F i n k f R G : M.obj}

theorem ZF.twinDef (h : ZF M) (v F : M.obj) : D3 M (TwinTest M v F) := by
  intro C i x y hi hx hy
  unfold TwinTest
  apply Ctx.ex
  refine Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift hi) C.head)
    (Ctx.disj (Ctx.edge h C.head (Ctx.lift hx) (Ctx.lift hy)) ?_)
  apply Ctx.ex
  apply Ctx.ex
  have b := Ctx.lift C.next.head
  have a := C.next.next.head
  exact Ctx.conj (h.flipDef _ _ _ _ (Ctx.const _ _) (Ctx.lift (Ctx.lift (Ctx.lift hy))) b)
    (Ctx.conj (h.flipDef _ _ _ _ (Ctx.const _ _) (Ctx.lift (Ctx.lift (Ctx.lift hx))) a)
      (Ctx.edge h (Ctx.lift (Ctx.lift C.head)) b a))

theorem ZF.twinCover (h : ZF M) (cf : Cover M (Cantor M) F) (v : M.obj) :
    ∃ G, Cover M (Cantor M) G ∧ ∀ i, M.mem i M.omega → ∀ x y,
      M.mem x (Cantor M) → M.mem y (Cantor M) →
        (M.atPair (M.app G i) x y ↔ TwinTest M v F i x y) := by
  obtain ⟨G,mg,ev⟩ := h.relations M.omega (Cantor M) (h.twinDef v F)
  refine ⟨G,⟨mg,?_⟩,ev⟩
  intro i hi x y n hx hy hn
  have thin := cf.2 i hi
  obtain ⟨a,b,m,ha,hb,hm,nm,xa,yb,first⟩ := thin _ _ _ hx hy hn
  obtain ⟨r,br⟩ := h.flip v b
  obtain ⟨s,as'⟩ := h.flip v a
  obtain ⟨c,d,k,hc,hd,hk,mk,rc,sd,second⟩ := thin _ _ _ (br.real h) (as'.real h) hm
  obtain ⟨p,dp⟩ := h.flip v d
  obtain ⟨q,cq⟩ := h.flip v c
  have ap := (as'.undo h ha).near dp sd
  have bq := (br.undo h hb).near cq rc
  refine ⟨p,q,k,dp.real h,cq.real h,hk,fun _ e => mk _ (nm _ e),xa.chain (ap.cut nm),
    yb.chain (bq.cut nm),?_⟩
  intro l t hl ht pl qt bad
  obtain ⟨W,ew,test⟩ := (ev i hi _ _ hl ht).mp bad
  rw [← (h.map_eval cf.1 ew).2] at test
  rcases test with e|⟨w,z,tw,lz,e⟩
  · exact first _ _ hl ht (ap.chain (pl.cut mk)) (bq.chain (qt.cut mk)) e
  · exact second w z (tw.real h) (lz.real h) ((cq.undo h hc).near tw qt)
      ((dp.undo h hd).near lz pl) e

theorem ZF.swappingMask (h : ZF M) {x y : M.obj}
    (hn : M.mem n M.omega) :
    ∃ v, M.sub v n ∧ ∀ a b, Near M x n a → Near M y n b →
      ∀ c d, Flip M v b c → Flip M v a d → Near M x n c ∧ Near M y n d := by
  obtain ⟨v,hv⟩ := h.sep n (P := fun j => ¬ (M.mem j x ↔ M.mem j y))
    (fun C _ hj => Ctx.neg (Ctx.iff (Ctx.mem hj (C.const _)) (Ctx.mem hj (C.const _))))
  refine ⟨v,fun _ e => ((hv _).mp e).1,?_⟩
  intro a b xa yb c d bc ad
  have both (j) (hj : M.mem j n) : (M.mem j x ↔ M.mem j c) ∧ (M.mem j y ↔ M.mem j d) := by
    rw [bc j,ad j,← yb _ hj,← xa _ hj,hv]
    have jw := h.omegaTrans _ hn _ hj
    by_cases e : M.mem j x <;> by_cases t : M.mem j y <;> simp [e,t,hj,jw]
  exact ⟨fun _ e => (both _ e).1,fun _ e => (both _ e).2⟩

theorem Flip.tail (e : Flip M v x y) (hn : M.mem n M.omega)
    (sub : M.sub v n) : EZero M x y := by
  refine ⟨n,hn,?_⟩
  intro j hj jn
  have nv : ¬ M.mem j v := fun f => jn (sub _ f)
  rw [e j]
  simp [nv,hj]

/-- A strict comparison invariant under independent finite changes
cannot contain a nonempty rectangle modulo a meagre set. -/
theorem ZF.asymThin (h : ZF M) [iu : IU611.ZF M] (bp : BP M (Cantor M) R)
    (asym : ∀ a b c d, M.mem a (Cantor M) → M.mem b (Cantor M) →
      M.mem c (Cantor M) → M.mem d (Cantor M) → EZero M b c → EZero M a d →
        M.atPair R a b → ¬ M.atPair R c d) : Thin M (Cantor M) R := by
  obtain ⟨O,F,op,cf,eq⟩ := bp
  refine ⟨F,cf,?_⟩
  intro x y hx hy edge
  apply Classical.byContradiction
  intro no
  have o := (eq _ _ hx hy (fun i hi e => no ⟨i,hi,e⟩)).mp edge
  obtain ⟨n,hn,rect⟩ := op _ _ hx hy o
  obtain ⟨v,sub,swap⟩ := h.swappingMask (x := x) (y := y) hn
  obtain ⟨G,cg,ev⟩ := h.twinCover cf v
  obtain ⟨a,b,ha,hb,xa,yb,avoid⟩ := h.singlePair cg hx hy hn
  obtain ⟨c,bc⟩ := h.flip v b
  obtain ⟨d,ad⟩ := h.flip v a
  obtain ⟨xc,yd⟩ := swap a b xa yb _ _ bc ad
  have clean (i) (hi : M.mem i M.omega) : ¬ TwinTest M v F i a b :=
    fun e => avoid _ hi ((ev i hi _ _ ha hb).mpr e)
  have u := (eq _ _ ha hb (fun i hi e => clean _ hi ⟨_,(cf.1.2 _ hi).2,.inl e⟩)).mpr
    (rect _ _ ha hb xa yb)
  have w := (eq _ _ (bc.real h) (ad.real h) (fun i hi e =>
    clean _ hi ⟨_,(cf.1.2 _ hi).2,.inr ⟨c,d,bc,ad,e⟩⟩)).mpr
      (rect _ _ (bc.real h) (ad.real h) xc yd)
  exact asym _ _ _ _ ha hb (bc.real h) (ad.real h) (bc.tail hn sub) (ad.tail hn sub) u w

end IU621
