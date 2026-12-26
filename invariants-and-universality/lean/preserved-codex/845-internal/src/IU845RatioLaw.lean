import IU845CutAdd
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {b : Base M}
variable {A B D' X Y T o m : M}

theorem Good.scaledZero (hm : Good b m) (nm : ¬ EmptySet m) (ha : Good b A)
    (ho : One b.w o) (h : Ratio b.w o m A X) (e : EmptySet A) : EmptySet X := by
  intro p px
  obtain ⟨_,⟨_,_,_,k⟩⟩ := show ∃ x : Fr b, Scale m A x from by
    obtain ⟨x,c⟩ := codeFrac b ((ho p).mp ((h p).mp px).1)
    exact ⟨x,(hm.ratio ha ho p c).mp ((h p).mp px)⟩
  obtain ⟨r,hr,_⟩ := hm.some nm
  obtain ⟨t,ta,_⟩ := k r hr
  exact e t ta

theorem Good.scaledAdd (hm : Good b m) (nm : ¬ EmptySet m) (ho : One b.w o)
    (ha : Good b A) (hb : Good b B) (hd : Good b D') (sub : Sub D' m)
    (s : CutSum b.w A B D') (a : Ratio b.w o m A X) (e : Ratio b.w o m B Y)
    (d : Ratio b.w o m D' T) : CutSum b.w X Y T := by
  obtain ⟨hx,ex⟩ := hm.scaled ha ho a
  obtain ⟨hy,ey⟩ := hm.scaled hb ho e
  obtain ⟨ht,et⟩ := hm.scaled hd ho d
  by_cases na : EmptySet A
  · refine .inl ⟨hm.scaledZero nm ha ho a na,?_⟩
    have eq : B = D' := by
      rcases s with ⟨_,t⟩|⟨u,t⟩|⟨n,_⟩
      · exact t
      · exact (b.Z.emptyEq u na).trans t
      · exact (n na).elim
    subst B
    exact hy.eq ht fun x => (ey x).trans (et x).symm
  by_cases nb : EmptySet B
  · refine .inr (.inl ⟨hm.scaledZero nm hb ho e nb,?_⟩)
    have eq : A = D' := by
      rcases s with ⟨n,_⟩|⟨_,t⟩|⟨_,n,_⟩
      · exact (na n).elim
      · exact t
      · exact (n nb).elim
    subst A
    exact hx.eq ht fun x => (ex x).trans (et x).symm
  have nx : ¬ EmptySet X := fun h => na fun i ia => h i (hm.transfer ha ho a i ia)
  have ny : ¬ EmptySet Y := fun h => nb fun i ib => h i (hm.transfer hb ho e i ib)
  have sum := s.sumAt ha hb na nb
  apply SumAt.cut _ hx hy ht nx ny
  intro z
  rw [et z]
  refine ⟨Scale.split ha hb hx hy nx ny ex ey sum,?_⟩
  rintro ⟨x,y,xa,yb,l⟩
  have t := Scale.combine hm nm ha hd sub sum ((ex x).mp xa) ((ey y).mp yb)
  exact (et z).mp (ht.down ((et _).mpr t) l.le)

theorem ratio_law (M : Type u) [L.Structure M] : RatioLawGoal M := by
  intro Z w C coin z o Y q ρ m f s law total ne g eq
  let b : Base M := ⟨Z,w,s.1⟩
  have hm : Good b m := (law.1.pair total).2
  have nm : ¬ EmptySet m := fun h => ne (Z.emptyEq h s.2.2.2.1)
  have ho : One b.w o := s.2.2.2.2.1
  have tr {A x : M} (a : At f A x) :
      ∃ v, At ρ A v ∧ Good b v ∧ Ratio w o m v x := by
    obtain ⟨v,h⟩ := law.1.get (g.pair a).1
    exact ⟨v,h,(law.1.pair h).2,(eq A v x h).mp a⟩
  refine ⟨⟨?_,g.2⟩,?_,?_,?_⟩
  · intro p pf
    obtain ⟨A,x,ab,_,op⟩ := g.1 p pf
    obtain ⟨_,_,h,r⟩ := tr (A := A) (x := x) ⟨p,pf,op⟩
    exact ⟨A,x,ab,(hm.scaled h ho r).1,op⟩
  · intro A x e a
    obtain ⟨v,h,hv,r⟩ := tr a
    exact hm.scaledZero nm hv ho r (law.2.1 _ _ e h)
  · intro A B T x y t dis uni ax by' tt
    obtain ⟨u',h,hu,r⟩ := tr ax
    obtain ⟨v,k,hv,r'⟩ := tr by'
    obtain ⟨l,p,hl,r''⟩ := tr tt
    exact hm.scaledAdd nm ho hu hv hl (law.mono Z s.1 p total (law.1.pair p).1.1)
      (law.2.2.1 _ _ _ _ _ _ dis uni h k p) r r' r''
  · intro seq graph dec van p hp pos
    obtain ⟨x,c⟩ := codeFrac b hp
    obtain ⟨y,ym,yp⟩ := hm.some nm
    have xp := c.positive.mp pos
    have small := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (hm.lt ym).le (Fr.nn x)) (by rw [mul_one]; exact c.frac.mp hp)
    obtain ⟨u',cu⟩ := codeEx (x*y)
    obtain ⟨i,A,v,ia,av,n⟩ := law.2.2.2 seq graph dec van u'
      (cu.frac.mpr small) (cu.positive.mpr (Fr.mulPos xp yp))
    obtain ⟨t,at'⟩ := g.get (law.1.pair av).1
    refine ⟨i,A,t,ia,at',?_⟩
    intro pt
    have hv : Good b v := (law.1.pair av).2
    have rt := (eq A v t av).mp at'
    obtain ⟨l,xl,_,low⟩ := (hm.ratio hv ho p c).mp ((rt p).mp pt)
    exact n (hv.mem cu (low y ym) (mul_lt_mul_of_pos_right xl yp))

/-- Normalize the particular sublaw and its representative on the
original Borel domain, preserving all completed preimages. -/
theorem normalize_positive_part {w C coin z o Y q U τ : M}
    (Z : ZF M) (s : Scope w C coin z o Y q) (hu : UF Y U)
    (ind : Indicator z o Y U τ) (part : PositivePart w C z o Y q τ) :
    Represented w C o Y q τ := by
  obtain ⟨σ,ρ,m,h,t,n,_,dom⟩ := part
  obtain ⟨f,g,⟨tot,unit⟩,r,pre⟩ := normalized_preimages Z s hu ind h t n dom
  have law := ratio_law M Z w C coin z o Y q ρ m f s h.1 tot n g r
  exact ⟨f,⟨law,(indicator_probability Z s hu (complete_ad Z s.1 s.2.1 hu) ind).1,pre⟩,unit⟩
end IU845
