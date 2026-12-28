import UpperRankFormula
set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M : ZFCModel.{0}} {κ : M.obj}

/-- In the original model there are internally infinite cardinals above
every ordinal below the inaccessible. This uses the actual power set of
a common ordinal bound and its diagonal, not external cardinal arithmetic. -/
theorem inaccessible_card_above (h : Inaccessible M κ) {a : M.obj} (ha : M.mem a κ) :
    ∃ b, M.mem b κ ∧ M.mem a b ∧ M.InfiniteCard b := by
  obtain ⟨q,qκ,aq,wq⟩ := max_index h.1.1 ha h.2.1
  obtain ⟨r,rκ,pr⟩ := h.2.2.2 _ qκ
  obtain ⟨b,bc,eq,br⟩ := initial (ord_mem h.1.1 rκ)
  have bκ : M.mem b κ := br.elim (fun e => e.symm ▸ rκ) (fun t => h.1.1.1 _ rκ _ t)
  have upper : M.AtMost (M.power q) b := ZFCModel.trans pr (small_of_equinum eq)
  have qlt : M.mem q b := by
    rcases ord_compare (ord_mem h.1.1 qκ) bc.1 with le|lt
    · obtain ⟨f,mf,fi⟩ := ZFCModel.trans upper (sub_bound le)
      obtain ⟨D,d⟩ := M.cut q (M.env f)
        (fun s => ∃ z, M.atPair (s 1) z (s 0) ∧ ¬ M.mem (s 0) z) (by int16410)
      change ∀ y, M.mem y D ↔ M.mem y q ∧
        ∃ z, M.atPair f z y ∧ ¬ M.mem y z at d
      have inpow := (M.laws.power_spec _ _).mpr (fun _ t => ((d _).mp t).1)
      have fD := mf.2 _ inpow
      have nh : ¬ M.mem (M.app f D) D := by
        intro hz
        obtain ⟨_,z,g,n⟩ := (d _).mp hz
        have id := fi _ _ (pair_domain mf g).1 inpow (map_at mf g)
        exact (id ▸ n) hz
      exact (nh ((d _).mpr ⟨fD.1,D,fD.2,nh⟩)).elim
    · exact lt
  have aq' : a = q ∨ M.mem a q := by
    rcases h.1.1.2.2 _ _ ha qκ with eq|lt|bad
    · exact Or.inl eq
    · exact Or.inr lt
    · exact (not_self _ _ (aq _ bad)).elim
  have wq' : M.omega = q ∨ M.mem M.omega q := by
    rcases h.1.1.2.2 _ _ h.2.1 qκ with eq|lt|bad
    · exact Or.inl eq
    · exact Or.inr lt
    · exact (not_self _ _ (wq _ bad)).elim
  exact ⟨b,bκ,aq'.elim (fun e => e.symm ▸ qlt) (fun t => bc.1.1 _ qlt _ t),
    bc,.inr (wq'.elim (fun e => e.symm ▸ qlt) (fun t => bc.1.1 _ qlt _ t))⟩

/-- The original nominal constant K, which is the internal aleph_omegaOne,
lies strictly below every inaccessible. Restrict its actual old enumeration
to coordinates with value below κ. Otherwise it would give an internally
small cofinal map, contrary to the original regularity predicate. -/
theorem inaccessible_K_mem (h : Inaccessible M κ) : M.mem M.K κ := by
  obtain ⟨inf,f,mf,_,roster⟩ := M.laws.K_spec
  rcases ord_compare inf.1.1 h.1.1 with includes|done
  · obtain ⟨R,rt⟩ := M.relate M.omegaOne κ (push f (push M.omega (M.env κ)))
      (fun s => M.atPair (s 2) (s 0) (s 1) ∨
        (s 1 = s 3 ∧ ¬ ∃ z, M.mem z (s 4) ∧ M.atPair (s 2) (s 0) z)) (by int16410)
    change M.Rel M.omegaOne κ R (fun i y => M.atPair f i y ∨
      (y = M.omega ∧ ¬ ∃ z, M.mem z κ ∧ M.atPair f i z)) at rt
    obtain ⟨g,mg,gp⟩ := select rt (fun i _ => by
      rcases Classical.em (∃ z, M.mem z κ ∧ M.atPair f i z) with ⟨y,hy,line⟩|no
      · exact ⟨y,hy,.inl line⟩
      · exact ⟨M.omega,h.2.1,.inr ⟨rfl,no⟩⟩)
    obtain ⟨b,hb,bb⟩ := small_bound h ⟨M.omegaOne,h.one,M.refl_bound _⟩ mg
    obtain ⟨d,dκ,bd,di⟩ := inaccessible_card_above h hb
    obtain ⟨i,hi,fd⟩ := (roster d).mp ⟨includes _ dκ,di⟩
    have gr : M.atPair f i d := fd ▸ (mf.2 _ hi).2
    have eq : M.app g i = d :=
      (gp i hi).elim (fun e => (map_at mf e).symm.trans fd) (fun ⟨_,n⟩ => (n ⟨d,dκ,gr⟩).elim)
    exact (not_self _ b ((ord_mem h.1.1 hb).1 _ (eq ▸ bb _ hi) _ bd)).elim
  · exact done

end IU13B2.Dyadic.InternalTree.Loom

