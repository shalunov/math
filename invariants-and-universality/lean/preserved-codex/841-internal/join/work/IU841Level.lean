import IU841BoxMass
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}


open IU842 (mass cyl)
variable {P p t A B D U H J : M}
variable {h : d.Inputs K}

theorem cylinderOrder (z : d.ZF) (space : spec P (fun x => sub x d.w))
    (lm : IU842.law d.z d.w (allY P) m) (lr : IU842.law d.z d.w (allY P) r)
    (n : NatI z) (le : ∀ x A, cyl P n.val x A →
      mass (zf842 z) m A ≤ mass (zf842 z) r A) :
    mass (zf842 z) m P ≤ mass (zf842 z) r P := by
  have : Nonempty M := ⟨d.z⟩
  have zz := zf842 z
  let R (i : M) := ∃ x A u v, cyl P i x A ∧ IU842.G m A u ∧ IU842.G r A v ∧ ¬IU842.sub u v
  by_contra bad
  have base : R d.z := ⟨d.z,P,_,_,zz.cylEmpty _ _,zz.atMass lm (subRefl _),
    zz.atMass lr (subRefl _),bad⟩
  obtain ⟨m',lm',tm⟩ := zz.forgetBorel lm
  obtain ⟨r',lr',tr⟩ := zz.forgetBorel lr
  have step : ∀ i j, d.N i → sc i j → R i → R j := by
    rintro i j ni sj ⟨x,A,u,v,ca,mu,rv,uv⟩
    have nj := nextN z ni sj
    obtain ⟨a,b,sb⟩ := zz.sides space ni x
    obtain ⟨B,cb,_,kb⟩ := zz.clopenCyl a nj P
    obtain ⟨D,cd,_,kd⟩ := zz.clopenCyl b nj P
    have ka : IU842.bor d.w P A := by
      obtain ⟨_,ca',_,k⟩ := zz.clopenCyl x ni P
      exact zz.cylUnique ca' ca ▸ zz.compactBorel k
    have addm := IU842.ZF.sideAdd lm' sj sb ca cb cd ((tm _ _).mpr ⟨ka,mu⟩)
      ((tm _ _).mpr ⟨zz.compactBorel kb,zz.atMass lm kb.1⟩)
      ((tm _ _).mpr ⟨zz.compactBorel kd,zz.atMass lm kd.1⟩)
    have addr := IU842.ZF.sideAdd lr' sj sb ca cb cd ((tr _ _).mpr ⟨ka,rv⟩)
      ((tr _ _).mpr ⟨zz.compactBorel kb,zz.atMass lr kb.1⟩)
      ((tr _ _).mpr ⟨zz.compactBorel kd,zz.atMass lr kd.1⟩)
    by_contra no
    have bd (w C : M) (cw : cyl P j w C) (cp : sub C P) : mass zz m C ≤ mass zz r C := by
      by_contra ne
      exact no ⟨w,C,_,_,cw,zz.atMass lm cp,zz.atMass lr cp,ne⟩
    exact uv (zz.cutMonotone (mass zz m B).ok (mass zz m D).ok (mass zz r B).ok
      (mass zz r D).ok addm addr (bd a B cb kb.1) (bd b D cd kd.1))
  obtain ⟨x,A,u,v,ca,mu,rv,uv⟩ := zz.induct R (by fm) base step _ n.nat
  rw [← zz.valMass lm mu,← zz.valMass lr rv] at uv
  exact uv (le _ _ ca)

theorem gridComm (h : d.Inputs K) (i j : NatI h.zf) :
    (grid h i 1).divN (denomPos h j) = (grid h j 1).divN (denomPos h i) := by
  rw [dividedGrid,dividedGrid,add_comm]

theorem levelBound (c : Paired h.zf P p t) (lm : IU842.law d.z d.w (allY P) m)
    (fair : FairMass h P m) (up : sub U P) (bp : sub B P)
    (i n : NatI h.zf)
    (big : ∀ y, E y B → ∃ A, sub A P ∧ grid h n 1 ≤ mass (zf842 h.zf) m A ∧
      ∀ V, Box p t A i.val y V → sub V U) :
    (mass (zf842 h.zf) m B).divN (denomPos h n) ≤ mass (zf842 h.zf) m U := by
  have z := zf842 h.zf
  obtain ⟨l,ll,el⟩ := z.restrictLaw lm bp
  obtain ⟨s,ps,_⟩ := z.lawPortionExists ll (denomPos h n)
  obtain ⟨ls,es⟩ := (z.lawPortionIff ll (denomPos h n)).mp ps
  obtain ⟨v,lv,ev⟩ := z.restrictLaw lm up
  obtain ⟨r,lr,er⟩ := push h.zf lv c.right
  have level (x C : M) (cc : cyl P i.val x C) : mass z s C ≤ mass z r C := by
    have cp : sub C P := fun _ t => ((cc _).mp t).1
    rw [es C cp,el C cp]
    by_cases ne : ∃ y, E y (z.meetSet C B)
    · obtain ⟨y,hy⟩ := ne
      obtain ⟨yc,yb⟩ := (z.meetDef _ _ _).mp hy
      obtain ⟨A,ap',b,box⟩ := big y yb
      obtain ⟨V,bv⟩ := boxExists h.zf c A i.val y
      obtain ⟨W,iw⟩ := z.inverseExists (fn842.mpr c.right) C
      rw [← pushMass h.zf lv lr er cp iw,ev _ (invInside c.right iw)]
      have vw : IU842.sub V (z.meetSet W U) := by
        intro w wv
        obtain ⟨a,b,_,wb,_,yb'⟩ := (bv w).mp wv
        exact (z.meetDef _ _ _).mpr ⟨(iw _).mpr ⟨b,wb,
          (cc b).mpr ⟨(apTyped c.right.1 wb).2,((cc _).mp yc).2.trans yb'⟩⟩,box V bv w wv⟩
      apply le_trans _ (z.massMono lm vw ((z.meetRight _ _).trans up))
      rw [boxMass c lm fair ap' i y V bv]
      apply le_trans (Mass.divMono _ (z.massMono lm (z.meetLeft _ _) cp))
      rw [fair _ _ _ cc,gridComm]
      exact Mass.divMono _ b
    · have eq : z.meetSet C B = d.z := z.ext fun x =>
        iff_of_false (fun a => ne ⟨x,a⟩) (z.empty x)
      rw [eq,z.massZero lm,(Mass.divZeroIff _ _).mpr rfl]
      exact Mass.nn _
  have b := cylinderOrder h.zf c.space ls lr i level
  rw [es _ (subRefl _),el _ (subRefl _),z.meetFull bp,
    ← pushMass h.zf lv lr er (subRefl _) (invWhole c.right),ev _ (subRefl _),
    z.meetFull up] at b
  exact b
end
end IU841.Link
