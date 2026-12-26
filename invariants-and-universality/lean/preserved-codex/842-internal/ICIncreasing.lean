import ICGrow
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

variable {κ D P T U W : V}
noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem increasesMono (fg : fn g (N w) (law z w (allY C)))
    (ff : fn f (N w) (fits z w C q κ))
    (steps : ∀ i j m n M, succ i j → G f i m → G f j n → G g i M →
      increase z w C Y q κ m M n)
    (im : G f i m) (jn : G f j n) (ij : sub i j) : leM m n := by
  have : Nonempty V := ⟨z⟩
  have refl {r : V} (lr : law z w (allY C) r) : leM r r :=
    (h.massLe lr lr).mpr (fun _ _ => le_rfl)
  have aux := h.induct (fun k => ∀ r, G f k r → sub i k → leM m r) (by fm) (by
    intro r zr iz
    have eq : i = z := h.antisymm iz (fun _ t => (h.empty _ t).elim)
    subst i
    rw [ff.unique zr im h.zero]
    exact refl (ff.typed im).2.1) (by
    intro k l nk kl ih r lr il
    by_cases eq : i = l
    · subst i
      rw [ff.unique lr im (ff.typed im).1]
      exact refl (ff.typed im).2.1
    have ik : sub i k := by
      rcases h.tri (ff.typed im).1 (h.nextMem nk kl) with t|v|v
      · rcases (kl i).mp t with u|u
        · exact h.transNat nk i u
        · exact u ▸ sub.refl _
      · exact (eq v).elim
      · exact (h.irreflexive _ (il _ v)).elim
    obtain ⟨u,ku⟩ := ff.val nk
    obtain ⟨M,km⟩ := fg.val nk
    have lm := (ff.typed im).2.1
    have lu := (ff.typed ku).2.1
    have inc := steps _ _ _ _ _ kl ku lr km
    apply (h.massLe lm (ff.typed lr).2.1).mpr
    intro a ac
    exact ((h.massLe lm lu).mp (ih u ku ik) a ac).trans
      (h.increaseGe inc (h.baseSlice (ff.typed ku).2 (fg.typed km).2) ac))
  exact aux j (ff.typed jn).1 n jn ij

theorem increasingSup (fq : fn q (members C) (members Y)) (pk : law z w (allY Y) κ)
    (ff : fn f (N w) (fits z w C q κ))
    (mono : ∀ i j m n, G f i m → G f j n → sub i j → leM m n) :
    ∃ R, fits z w C q κ R ∧ (∀ i m, G f i m → leM m R) ∧
      ∀ d : Mass h, (∀ i m, G f i m → mass h m C + d ≤ mass h R C) → d = 0 := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨B,pB⟩ := h.repl w (G f) (by fm) ff.2
  have ok (m : V) (mb : e m B) : fits z w C q κ m := by
    obtain ⟨_,_,im⟩ := (pB _).mp mb
    exact (ff.typed im).2
  obtain ⟨b,zb⟩ := ff.val h.zero
  have ins {i m : V} (im : G f i m) := (pB _).mpr ⟨i,(ff.typed im).1,im⟩
  obtain ⟨R,sR,oR⟩ := h.supAllowed fq pk ok ⟨b,ins zb⟩ (by
    intro m n mb nb
    obtain ⟨i,ni,im⟩ := (pB _).mp mb
    obtain ⟨j,nj,jn⟩ := (pB _).mp nb
    rcases le_total (⟨i,ni⟩ : NN h) ⟨j,nj⟩ with ij|ji
    · exact ⟨n,nb,mono i j m n im jn ij,mono j j n n jn jn (.refl _)⟩
    · exact ⟨m,mb,mono i i m m im im (.refl _),mono j i n m jn im ji⟩)
  have ps {a : V} (ac : sub a C) := sR.2 _ _ (h.atMass sR.1 ac)
  refine ⟨R,oR,fun _ _ im => (h.massLe (ff.typed im).2.1 sR.1).mpr
    (fun a ac => h.leSup (ff.typed im).2.1 (ins im) ac _ (ps ac)),?_⟩
  intro d le
  have all : mass h R C + d ≤ mass h R C := by
    apply h.compareCuts (mass h R C + d).ok (mass h R C).ok
    intro p t
    obtain ⟨u,v,ua,vd,lt⟩ := h.budgetSplit (mass h R C).ok d.ok (Mass.sum _ _) p t
    have ex : ∃ i m, G f i m ∧ permits (mass h m C).val u := by
      rcases ua with nz|⟨x,xr,o⟩
      · exact ⟨_,_,zb,.inl nz⟩
      · obtain ⟨m,r,mb,mr,tr⟩ := (ps (.refl _) x).mp xr
        obtain ⟨i,_,im⟩ := (pB _).mp mb
        rw [← h.valMass (ok _ mb).1 mr] at tr
        exact ⟨_,_,im,.inr ⟨x,tr,o⟩⟩
    obtain ⟨i,m,im,mu⟩ := ex
    exact G.liftSub (le _ _ im) (h.budgetBound (mass h m C).ok d.ok (Mass.sum _ _) mu vd lt)
  exact le_antisymm (by simpa only [add_zero] using
    (le_of_add_le_add_left (show mass h R C + d ≤ mass h R C + 0 by rwa [add_zero])))
    (Mass.nn _)
end ZF
end
end IU842
