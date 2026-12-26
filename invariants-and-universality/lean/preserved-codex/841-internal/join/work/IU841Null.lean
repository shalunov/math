import IU841Ideals
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {L m u : M}

theorem squeezeNull (h : d.Inputs K)
    (c : Coupled d (IU842.allY d.C) L m)
    (lm : IU842.law d.z d.w (IU842.allY d.C) m) (uc : sub u d.C)
    (bd : ∀ i : NatI h.zf, IU842.mass (zf842 h.zf) m u ≤ grid h i 1) :
    ap L u d.O := by
  have e : IU842.mass (zf842 h.zf) m u = 0 := by
    apply le_antisymm _ (Mass.nn _)
    apply NN.squeeze
    intro i
    rw [zero_add]
    exact (bd i).trans (gridSmall h i)
  have t := (zf842 h.zf).atMass lm uc
  rw [e] at t
  exact c.backward h t (matchZero h)

theorem verticalNull (h : d.Inputs K) (hl : d.fair L) (V : M) (hv : d.test L V)
    (t : M) (tc : E t d.C) : d.Null L (fun x => d.vertical V x t) := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  obtain ⟨G,_,ge⟩ := h.verticalSet V
  obtain ⟨u,hu⟩ := z.sep d.C (fun x => IU842.G G x t) (by fm)
  obtain ⟨m,c⟩ := toCuts h (allNamed h.zf d.C) hl.1.1.1
  have lm := (c.law h (z.fullField d.C)).mp hl.1.1
  refine ⟨u,squeezeNull h c lm (fun _ xu => ((hu _).mp xu).1) ?_,
    fun x hx => (hu x).mpr ⟨hx.1,(ge _ _).mpr hx⟩⟩
  intro i
  obtain ⟨a,⟨_,ia⟩,_⟩ := hv.1.2 _ i.next.nat
  have ne : i.next.val ≠ d.z := fun e => (NN.nextGt i).not_ge
    ((NN.ext e : i.next = 0).le.trans (NN.nonneg _))
  obtain ⟨v,e,⟨b,hb,bv⟩,ep,ve⟩ := hv.2 _ _ t ia ne tc
  have ub : sub u b := by
    intro x xu
    obtain ⟨xc,g⟩ := (hu _).mp xu
    exact (hb x).mpr ⟨xc,((ge _ _).mp g).2.2 _ _ ia ne⟩
  refine (z.massMono lm ub (apTyped c.code.1 bv).1).trans
    (le_trans ((matchOrder h (cutMassAt h c lm bv) (epsMatch h i.next ep)).mp ve) ?_)
  rw [← gridStep h i]
  exact (gridLe h _ _ _).mpr (le_add_of_nonneg_right (NN.nonneg _))

theorem countableNull (h : d.Inputs K) (hl : d.fair L)
    (G : M) (rg : rel (el d.C) (el d.C) G)
    (b : M) (_bc : sub b d.C) (f : M) (ff : fn (el b) d.N f)
    (inj : ∀ x t n, ap f x n → ap f t n → x = t)
    (null : ∀ t, E t b → d.Null L (fun x => ap G x t)) :
    d.Null L (fun x => ∃ t, E t b ∧ ap G x t) := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  let B (i x : M) := ∃ t, IU842.G f t i ∧ IU842.G G x t
  let R (i a : M) := ∀ x, IU842.e x a ↔ IU842.e x d.C ∧ B i x
  obtain ⟨g,hg,eg⟩ := z.assign d.w R (by unfold R B; fm) (IU842.allY d.C) (by
    intro i _
    obtain ⟨a,ea⟩ := z.sep d.C (B i) (by unfold B; fm)
    exact ⟨a,ea,fun _ r => h.zf.unique r ea⟩) (by
      intro i a _ r x xa
      exact ((r _).mp xa).1)
  have F := z.fullField d.C
  obtain ⟨u,uc,un⟩ := F.unions g hg
  obtain ⟨m,c⟩ := toCuts h (allNamed h.zf d.C) hl.1.1.1
  have lm := (c.law h F).mp hl.1.1
  refine ⟨u,squeezeNull h c lm uc ?_,?_⟩
  · intro i
    refine geometricCut h lm hg i un ?_
    intro j a ja
    have ra := ((eg _ _).mp ja).2
    have az : ap L a d.O := by
      by_cases ex : ∃ t, ap f t j.val
      · obtain ⟨t,tj⟩ := ex
        obtain ⟨q,qz,nq⟩ := null t (apTyped ff.1 tj).1
        apply subNull h hl.1.1 qz
        intro x xa
        obtain ⟨_,s,sj,xs⟩ := (ra _).mp xa
        obtain rfl := inj s t _ sj tj
        exact nq x xs
      · apply subNull h hl.1.1 hl.1.1.2.1
        intro x xa
        obtain ⟨_,s,sj,_⟩ := (ra _).mp xa
        exact (ex ⟨s,sj⟩).elim
    have eq : IU842.mass z m a = 0 := Mass.ext (z.valMass lm (c.forward h az (matchZero h)))
    rw [eq]
    exact Mass.nn _
  · rintro x ⟨t,tb,xt⟩
    obtain ⟨i,⟨ni,ti⟩,_⟩ := ff.2 _ tb
    obtain ⟨a,ia⟩ := hg.val ni
    exact (un x).mpr ⟨i,a,ni,ia,(((eg _ _).mp ia).2 x).mpr
      ⟨(apTyped rg xt).1,t,ti,xt⟩⟩
end
end IU841.Link
