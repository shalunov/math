import Branch621
open IU16410
namespace IU621
universe u

/-- The bits used to reach y below n agree with the source x. -/
def Fits (M : Sets.{u}) (P x n y : M.obj) : Prop :=
  ∀ j, M.mem j n → Fork M P y j → ∀ i, RankAt M P y j i → (M.mem j y ↔ M.mem i x)

def Decodes (M : Sets.{u}) (P x y : M.obj) : Prop := Fits M P x M.omega y

variable {M : Sets.{u}} {P x y z a b i j n m : M.obj}

theorem ZF.fitsDef (h : ZF M) (P : M.obj) : D3 M (Fits M P) := by
  intro C x n y hx hn hy
  unfold Fits
  apply Ctx.all
  refine Ctx.imp (Ctx.mem C.head (Ctx.lift hn))
    (Ctx.imp (forkDef _ _ _ _ _ (Ctx.lift hy) C.head) ?_)
  apply Ctx.all
  have y := Ctx.lift (Ctx.lift hy)
  exact Ctx.imp (h.rankDef _ _ _ _ _ y (Ctx.lift C.head) C.next.head)
    (Ctx.iff (Ctx.mem (Ctx.lift C.head) y) (Ctx.mem C.next.head (Ctx.lift (Ctx.lift hx))))

theorem ZF.decodeDef (h : ZF M) (P : M.obj) : D2 M (Decodes M P) :=
  fun C _ _ hx hy => h.fitsDef _ _ _ _ _ hx (C.const _) hy

theorem nearSelf (M : Sets.{u}) (x n : M.obj) : Near M x n x := fun _ _ => Iff.rfl

theorem Fits.cut (f : Fits M P x n y) (sub : M.sub m n) : Fits M P x m y :=
  fun j hj => f j (sub _ hj)

theorem Fits.move (f : Fits M P x n y) (h : ZF M) (hn : M.mem n M.omega)
    (e : Near M y n z) : Fits M P x n z := by
  intro j hj split i r
  have ej : Near M y (M.succ j) z :=
    e.cut (fun _ a => (h.succMem.mp a).elim (h.natTrans hn _ hj _) (fun t => t.symm ▸ hj))
  exact (e _ hj).symm.trans (f _ hj (ej.rev.fork h split) _
    (r.transport h (h.omegaTrans _ hn _ hj) (e.rev.cut (h.natTrans hn _ hj))))

theorem ZF.firstDifference (h : ZF M) (ne : ¬ Near M y n z) (o : M.Ordinal n) :
    ∃ j, M.mem j n ∧ Near M y j z ∧ ¬ (M.mem j y ↔ M.mem j z) := by
  have d : D1 M (fun i => ¬ (M.mem i y ↔ M.mem i z)) :=
    fun C _ hi => Ctx.neg (Ctx.iff (Ctx.mem hi (C.const _)) (Ctx.mem hi (C.const _)))
  obtain ⟨s,hs⟩ := h.sep n d
  have ex : ∃ i, M.mem i s := by
    apply Classical.byContradiction
    intro no
    exact ne (fun i hi => Classical.byContradiction (fun e => no ⟨i,(hs i).mpr ⟨hi,e⟩⟩))
  obtain ⟨j,hj,mn⟩ := h.minOrd o (fun _ e => ((hs _).mp e).1) ex
  obtain ⟨jn,bit⟩ := (hs _).mp hj
  refine ⟨j,jn,?_,bit⟩
  intro i hi
  apply Classical.byContradiction
  intro b
  rcases mn i ((hs i).mpr ⟨o.1 _ jn _ hi,b⟩) with rfl|e
  · exact h.irrefl _ hi
  · exact h.asym hi e

theorem ZF.realExt (h : ZF M) (hy : M.mem y (Cantor M)) (hz : M.mem z (Cantor M))
    (near : Near M y M.omega z) : y = z :=
  h.ext _ _ fun i => ⟨fun m => (near _ ((h.power _ _).mp hy i m)).mp m,
    fun m => (near _ ((h.power _ _).mp hz i m)).mpr m⟩

theorem Fits.close (fy : Fits M P x n y) (fz : Fits M P a n z) (h : ZF M)
    (hy : M.mem y P) (hz : M.mem z P) (hn : M.mem n M.omega) (e : Near M x n a) :
    Near M y n z := by
  apply Classical.byContradiction
  intro ne
  have ord : M.Ordinal n := ⟨h.natTrans hn,
    fun _ t => h.natTrans (h.omegaTrans _ hn _ t),
    fun _ _ g v => h.omegaOrd.2.2 _ _ (h.omegaTrans _ hn _ g) (h.omegaTrans _ hn _ v)⟩
  obtain ⟨j,hj,yz,b⟩ := h.firstDifference ne ord
  have jw := h.omegaTrans _ hn _ hj
  obtain ⟨i,_,ri⟩ := h.rankTotal P y jw
  have le := (h.rankAgree jw ri ri (nearSelf _ _ _)).2
  have inn := (h.succMem.mp le).elim (h.natTrans hn _ hj _) (fun q => q.symm ▸ hj)
  exact b ((fy j hj ⟨z,hz,yz,b⟩ i ri).trans ((e _ inn).trans
    (fz j hj ⟨y,hy,yz.rev,fun d => b d.symm⟩ i (ri.transport h jw yz)).symm))

theorem ZF.finiteFit (h : ZF M) (pp : Perfect M P) (x : M.obj) (hn : M.mem n M.omega) :
    ∃ y, M.mem y P ∧ Fits M P x n y := by
  have d : D1 M (fun n => ∃ y, M.mem y P ∧ Fits M P x n y) := by
    intro C n hn
    apply Ctx.ex
    exact Ctx.conj (Ctx.mem C.head (Ctx.const _ _))
      (h.fitsDef _ _ _ _ _ (Ctx.const _ _) (Ctx.lift hn) C.head)
  obtain ⟨y,hy⟩ := pp.2.1
  apply h.induct d ⟨y,hy,fun j e => (h.empty j e).elim⟩ _ _ hn
  rintro n hn ⟨y,hy,fy⟩
  obtain ⟨i,_,r⟩ := h.rankTotal P y hn
  have extend {z} (hz : M.mem z P) (e : Near M y n z)
      (bit : Fork M P z n → (M.mem n z ↔ M.mem i x)) :
      ∃ a, M.mem a P ∧ Fits M P x (M.succ n) a := by
    refine ⟨z,hz,?_⟩
    intro j hj split k s
    rcases h.succMem.mp hj with p|rfl
    · exact (fy.move h hn e) _ p split k s
    · rw [← (h.rankAgree hn r s e).1]
      exact bit split
  by_cases good : M.mem n y ↔ M.mem i x
  · exact extend hy (nearSelf _ _ _) (fun _ => good)
  by_cases fork : Fork M P y n
  · obtain ⟨z,hz,e,b⟩ := fork
    apply extend hz e
    intro _
    by_cases q : M.mem n y
    · exact iff_of_false (fun p => b (iff_of_true q p)) (fun p => good (iff_of_true q p))
    · exact iff_of_true (Classical.byContradiction fun p => b (iff_of_false q p))
        (Classical.byContradiction fun p => good (iff_of_false q p))
  · exact extend hy (nearSelf _ _ _) (fun e => (fork e).elim)

/-- The unique compatible bit at a stage is separated into an internal real.
No sequence of arbitrarily chosen extensions is used. -/
theorem ZF.decode (h : ZF M) (pp : Perfect M P) (x : M.obj) :
    ∃ y, M.mem y P ∧ Decodes M P x y := by
  let D := fun j => ∃ n z, n = M.succ j ∧ M.mem z P ∧ Fits M P x n z ∧ M.mem j z
  have d : D1 M D := by
    intro C j hj
    unfold D
    apply Ctx.ex
    apply Ctx.ex
    have n := Ctx.lift C.head
    have z := C.next.head
    have i := Ctx.lift (Ctx.lift hj)
    exact Ctx.conj (h.succDef _ _ _ i n) (Ctx.conj (Ctx.mem z (Ctx.const _ _))
      (Ctx.conj (h.fitsDef _ _ _ _ _ (Ctx.const _ _) n z) (Ctx.mem i z)))
  obtain ⟨y,hy⟩ := h.sep M.omega d
  have real : M.mem y (Cantor M) := (h.power _ _).mpr (fun _ e => ((hy _).mp e).1)
  have agree {n z} (hn : M.mem n M.omega) (hz : M.mem z P) (f : Fits M P x n z) :
      Near M y n z := by
    intro j hj
    have jw := h.omegaTrans _ hn _ hj
    have sub : M.sub (M.succ j) n := fun _ a =>
      (h.succMem.mp a).elim (h.natTrans hn _ hj _) (fun b => b.symm ▸ hj)
    refine ⟨?_,fun m => (hy _).mpr ⟨jw,_,z,rfl,hz,f.cut sub,m⟩⟩
    intro jy
    obtain ⟨_,_,w,rfl,hw,g,jw'⟩ := (hy _).mp jy
    exact (g.close (f.cut sub) h hw hz (h.next jw) (nearSelf _ _ _) _
      (h.succMem.mpr (.inr rfl))).mp jw'
  have pg : M.mem y P := by
    apply pp.2.2.1 y real
    intro n hn
    obtain ⟨z,hz,f⟩ := h.finiteFit pp x hn
    exact ⟨z,hz,agree hn hz f⟩
  refine ⟨y,pg,?_⟩
  intro n hn
  obtain ⟨z,hz,f⟩ := h.finiteFit pp x (h.next hn)
  exact (f.move h (h.next hn) (agree (h.next hn) hz f).rev) n (h.succMem.mpr (.inr rfl))

end IU621
