import SharpActualEMMarkedFamily
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 21500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {a b A U W F O R : V.obj}

def sharpEMEarlier (V : ZFCModel.{0}) (F x y : V.obj) : Prop :=
  ∃ i Y, V.atPair F i Y ∧ V.mem x Y ∧ ¬ V.mem y Y

/-- Sort by first appearance and retain the tie order within strata.
The same internal relation works on every level of this one history. -/
theorem sharp_actual_em_initial_order (oa : V.Ordinal a)
    (hist : relativeHistory V (sharpMarkedDefBase V A) a F) (last : V.atPair F a U)
    (ties : sharpEMMinima V U R) :
    ∃ O, sharpEMMinima V U O ∧
      V.Rel U U O (fun x y => sharpEMEarlier V F x y ∨
        (¬ sharpEMEarlier V F y x ∧ V.atPair R x y)) ∧
      ∀ b W, V.Ordinal b → (b = a ∨ V.mem b a) → relativeLast V (sharpMarkedDefBase V A) b W →
        V.sub W U ∧ sharpEMMinima V W O ∧
          ∀ x y, V.mem x W → V.mem y U → ¬ V.mem y W → V.atPair O x y := by
  have stages := sharp_actual_em_history_stages oa hist
  have top := stages a ((V.mem_succ _ _).mpr (.inr rfl)) _ last
  have os := sharp_em_succ_ordinal oa
  have original := hist
  obtain ⟨_,_,rfl,m,_⟩ := hist
  obtain ⟨O,r⟩ := V.relate U U (push F (V.env R))
    (fun s => sharpEMEarlier V (s 2) (s 0) (s 1) ∨
      (¬ sharpEMEarlier V (s 2) (s 1) (s 0) ∧ V.atPair (s 3) (s 0) (s 1)))
    (by unfold sharpEMEarlier; int16410)
  change V.Rel U U O (fun x y => sharpEMEarlier V F x y ∨
    (¬ sharpEMEarlier V F y x ∧ V.atPair R x y)) at r
  have asym (x y : V.obj) (xu : V.mem x U) (yu : V.mem y U)
      (xy : V.atPair O x y) (yx : V.atPair O y x) : False := by
    rcases (r.2 _ _ xu yu).mp xy with e|e <;> rcases (r.2 _ _ yu xu).mp yx with f|f
    · obtain ⟨i,Z,iz,xz,yz⟩ := e
      obtain ⟨j,L,jl,yl,xl⟩ := f
      have ia := (pair_domain m iz).1
      have ja := (pair_domain m jl).1
      rcases os.2.2 _ _ ia ja with ij|ij|ji
      · subst j
        exact xl (((map_at m iz).symm.trans (map_at m jl)) ▸ xz)
      · exact xl ((stages j ja _ jl).2.1 i Z ij iz _ xz)
      · exact yz ((stages i ia _ iz).2.1 j L ji jl _ yl)
    · exact f.1 e
    · exact e.1 f
    · exact ties.1 x y xu yu e.2 f.2
  have wo : sharpEMMinima V U O := by
    refine ⟨asym,?_⟩
    rintro X xu ⟨z,zx⟩
    obtain ⟨N,nr⟩ := V.cut (V.succ a) (push F (V.env X))
      (fun s => ∃ Y x, V.atPair (s 1) (s 0) Y ∧ V.mem x Y ∧ V.mem x (s 2)) (by int16410)
    change ∀ i, V.mem i N ↔ V.mem i (V.succ a) ∧ ∃ Y x, V.atPair F i Y ∧ V.mem x Y ∧ V.mem x X at nr
    have an := (nr a).mpr ⟨(V.mem_succ _ _).mpr (.inr rfl),U,z,last,xu _ zx,zx⟩
    obtain ⟨i,inn,min⟩ := V.laws.foundation N (nonempty_set an)
    obtain ⟨ia,Y,u,iy,uy,ux⟩ := (nr i).mp inn
    obtain ⟨K,kr⟩ := V.cut X (V.env Y) (fun s => V.mem (s 0) (s 1)) (by int16410)
    change ∀ x, V.mem x K ↔ V.mem x X ∧ V.mem x Y at kr
    obtain ⟨x,xk,first⟩ := ties.2 K (fun _ h => xu _ ((kr _).mp h).1)
      ⟨u,(kr _).mpr ⟨ux,uy⟩⟩
    obtain ⟨xx,xy⟩ := (kr _).mp xk
    refine ⟨x,xx,fun y yx => ?_⟩
    by_cases yy : V.mem y Y
    · rcases first y ((kr _).mpr ⟨yx,yy⟩) with e|e
      · exact .inl e
      refine .inr ((r.2 _ _ (xu _ xx) (xu _ yx)).mpr (.inr ⟨?_,e⟩))
      rintro ⟨j,L,jl,yl,xl⟩
      have ja := (pair_domain m jl).1
      rcases os.2.2 _ _ ia ja with eq|ij|ji
      · subst j
        exact xl (((map_at m iy).symm.trans (map_at m jl)) ▸ xy)
      · exact xl ((stages j ja _ jl).2.1 i Y ij iy _ xy)
      · exact min _ ji ((nr _).mpr ⟨ja,L,y,jl,yl,yx⟩)
    · exact .inr ((r.2 _ _ (xu _ xx) (xu _ yx)).mpr (.inl ⟨i,Y,iy,xy,yy⟩))
  refine ⟨O,wo,r,?_⟩
  rintro b W ob ba ⟨J,hj,jw⟩
  have bs := (V.mem_succ _ _).mpr ba.symm
  have eq := relative_history_coherent oa ob (fun Y Z L h k => by
    obtain ⟨_,_,un⟩ := sharp_marked_def_base_exists_unique V A Y
    exact (un Z h).trans (un L k).symm) original hj b bs ((V.mem_succ _ _).mpr (.inr rfl))
  obtain ⟨_,_,rfl,jm,_⟩ := hj
  have fw : V.atPair F b W := (eq.trans (map_at jm jw)) ▸ (m.2 b bs).2
  have sub : V.sub W U := by
    rcases ba with e|lt
    · subst b
      exact ((map_at m last).symm.trans (map_at m fw)) ▸ (fun _ h => h : V.sub U U)
    · exact top.2.1 b W lt fw
  exact ⟨sub,⟨fun x y xw yw => asym x y (sub _ xw) (sub _ yw),
    fun X xw => wo.2 X (fun z zx => sub _ (xw _ zx))⟩,
    fun x y xw yu yw => (r.2 _ _ (sub _ xw) yu).mpr (.inl ⟨b,W,fw,xw,yw⟩)⟩

variable {G : SharpEMDecoder V}
  {E D I S P B L E' D' I' S' P' B' L' R' g c : V.obj}

/-- Literal agreement on the full graph of a compiled ordinary Skolem row.
Elementarity supplies existence in W, and the common initial order forces
the large and small minima to coincide, including on false rows. -/
theorem sharp_actual_em_initial_selector
    (left : SharpEMReads G W A E D I S R P) (right : SharpEMReads G U A E' D' I' S' R' P')
    (small : SharpEMChoice V D W O R B L) (big : SharpEMChoice V D' U O R' B' L')
    (sub : V.sub W U)
    (prior : ∀ x y, V.mem x W → V.mem y U → ¬ V.mem y W → V.atPair O x y)
    (elem : ∀ v : Nat → V.obj, (∀ n, V.mem (v n) W) → ∀ p : Formula,
      sharpClassSat V.mem (fun x => V.mem x W) v p ↔ sharpClassSat V.mem (fun x => V.mem x U) v p)
    {p : Formula} (cert : SharpEMOrdinaryCode G p c) (gm : V.Map g V.omega W) :
    let i := V.ordered c g
    (V.mem i B ↔ V.mem i B') ∧
    (∀ x, V.atPair L i x ↔ V.atPair L' i x) ∧
    (V.mem i B' → V.mem (V.app L' i) W) := by
  let i := V.ordered c g
  let s (n : Nat) := V.app g (sharpTag V n)
  have sw (n : Nat) := (gm.2 _ (emCompiler_sharp_tag_natural V n)).1
  have gu := sharp_em_map_widen gm sub
  have same (x : V.obj) (xw : V.mem x W) :
      V.atPair R i x ↔ V.atPair R' i x := by
    refine (sharp_em_ordinary_terminal left cert gm xw).trans
      ((elem (push x s) ?_ p).trans (sharp_em_ordinary_terminal right cert gu (sub _ xw)).symm)
    intro n
    cases n with
    | zero => exact xw
    | succ n => exact sw n
  have cc := sharp_actual_em_ordinary_valid cert
  have id : V.mem i D := (left.nodes _).mpr ⟨c,g,cc,(left.env _).mpr gm,rfl⟩
  have id' : V.mem i D' := (right.nodes _).mpr ⟨c,g,cc,(right.env _).mpr gu,rfl⟩
  have dom : V.mem i B ↔ V.mem i B' := by
    constructor
    · intro ib
      obtain ⟨_,x,xw,rx⟩ := (small.dom _).mp ib
      exact (big.dom _).mpr ⟨id',x,sub _ xw,(same x xw).mp rx⟩
    · intro ib
      obtain ⟨_,y,yu,ry⟩ := (big.dom _).mp ib
      have large : sharpClassSat V.mem (fun x => V.mem x U) s (.imp (.all (.imp p .bot)) .bot) :=
        fun h => h y yu ((sharp_em_ordinary_terminal right cert gu yu).mp ry)
      have little := (elem s sw _).mpr large
      apply Classical.byContradiction
      intro no
      exact little (fun x xw h => no ((small.dom i).mpr ⟨id,x,xw,
        (sharp_em_ordinary_terminal left cert gm xw).mpr h⟩))
  have forward (x : V.obj) (lx : V.atPair L i x) : V.atPair L' i x := by
    obtain ⟨ib,xw,rx,min⟩ := (small.graph i x).mp lx
    refine (big.graph i x).mpr ⟨dom.mp ib,sub _ xw,(same x xw).mp rx,?_⟩
    intro y yu ry
    by_cases yw : V.mem y W
    · exact min y yw ((same y yw).mpr ry)
    · exact .inr (prior x y xw yu yw)
  have eq (ib : V.mem i B') : V.app L' i = V.app L i :=
    map_at big.map (forward _ (small.map.2 _ (dom.mpr ib)).2)
  refine ⟨dom,fun x => ⟨forward x,?_⟩,fun ib => (eq ib).symm ▸ (small.map.2 _ (dom.mpr ib)).1⟩
  intro lx
  have ib := (pair_domain big.map lx).1
  exact ((eq ib).symm.trans (map_at big.map lx)) ▸ (small.map.2 _ (dom.mpr ib)).2

end IU13B2.Dyadic.InternalTree.Loom
