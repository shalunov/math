import DiagramTruth1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {V F N W U L A b r C f i j k' : M.obj}

theorem triple (a : M.mem i M.K) (b : M.mem j M.K) (c : M.mem k' M.K) :
    ∃ t, M.Map t M.omega M.K ∧ FinRange M t ∧
      M.app t M.empty = i ∧ M.app t M.one = j ∧ M.app t M.two = k' := by
  obtain ⟨R,l⟩ := M.relate M.omega M.K
    (push M.empty (push M.one (push i (push j (M.env k')))))
    (fun s => (s 0 = s 2 ∧ s 1 = s 4) ∨ (s 0 = s 3 ∧ s 1 = s 5) ∨
      (s 0 ≠ s 2 ∧ s 0 ≠ s 3 ∧ s 1 = s 6)) (by sets16410)
  change M.Rel M.omega M.K R (fun u v => (u = M.empty ∧ v = i) ∨
    (u = M.one ∧ v = j) ∨ (u ≠ M.empty ∧ u ≠ M.one ∧ v = k')) at l
  obtain ⟨t,m,d⟩ := ZFCModel.select l (fun u _ => by
    by_cases h : u = M.empty
    · exact ⟨i,a,.inl ⟨h,rfl⟩⟩
    by_cases p : u = M.one
    · exact ⟨j,b,.inr (.inl ⟨p,rfl⟩)⟩
    exact ⟨k',c,.inr (.inr ⟨h,p,rfl⟩)⟩)
  have z := M.laws.infinity.1.1
  have o : M.mem M.one M.omega := M.laws.infinity.1.2 _ z
  have v : M.mem M.two M.omega := M.laws.infinity.1.2 _ o
  have no : M.two ≠ M.one :=
    fun e => M.succ_ne _ (M.succ_inj o z e)
  refine ⟨t,m,?_,?_,?_,?_⟩
  · refine ⟨M.adjoin (M.adjoin (M.adjoin M.empty i) j) k',
      finite_insert (finite_insert (finite_insert (empty_finite M))),m.1,
      fun u hu => ⟨?_,(m.2 _ hu).2⟩⟩
    rw [M.adjoin_iff,M.adjoin_iff,M.adjoin_iff]
    rcases d _ hu with p|p|p
    · exact .inl (.inl (.inr p.2))
    · exact .inl (.inr p.2)
    · exact .inr p.2.2
  · rcases d _ z with p|p|p
    · exact p.2
    · exact (M.succ_ne _ p.1.symm).elim
    · exact (p.1 rfl).elim
  · rcases d _ o with p|p|p
    · exact (M.succ_ne _ p.1).elim
    · exact p.2
    · exact (p.2.1 rfl).elim
  · rcases d _ v with p|p|p
    · exact (M.succ_ne _ p.1).elim
    · exact (no p.1).elim
    · exact p.2.2

theorem Witness.test (w : Witness M X V F N W U)
    (mr : M.Map r M.K X) (nf : Naming M F N r f)
    (a : M.mem i M.K) (b : M.mem j M.K) (c : M.mem k' M.K)
    {P : M.obj → M.obj → M.obj → Prop}
    (u : Defines M F V (fun x => P (M.app x M.empty) (M.app x M.one) (M.app x M.two))) :
    P (M.app r i) (M.app r j) (M.app r k') ↔
      Large M U (fun Y => P (M.app Y (M.app f i)) (M.app Y (M.app f j)) (M.app Y (M.app f k'))) := by
  obtain ⟨C,hc,e⟩ := u
  obtain ⟨t,m,fin,h0,h1,h2⟩ := triple a b c
  obtain ⟨v,mv,d⟩ := post m nf.1
  have z := M.laws.infinity.1.1
  have o : M.mem M.one M.omega := M.laws.infinity.1.2 _ z
  have y : M.mem M.two M.omega := M.laws.infinity.1.2 _ o
  have read {H A g : M.obj} (p : M.Map H A X) (s : M.Map g M.omega A) :
      Holds M H g C ↔ P (M.app H (M.app g M.empty)) (M.app H (M.app g M.one))
        (M.app H (M.app g M.two)) := by
    obtain ⟨x,mx,q⟩ := post s p
    rw [holds_iff w.calculus.semantics hc p s mx ((subst_iff p s mx).mpr q),e]
    dsimp only
    rw [
      q _ z,q _ o,q _ y]
    exact ⟨And.right,fun h => ⟨(w.calculus.space _).mpr mx,h⟩⟩
  have main := w.truth mr nf m fin mv ((subst_iff nf.1 m mv).mpr d) hc
  rw [read mr m,h0,h1,h2] at main
  have aux (Y) (hy : M.mem Y W) :
      Holds M Y v C ↔ P (M.app Y (M.app f i)) (M.app Y (M.app f j)) (M.app Y (M.app f k')) := by
    rw [read ((w.space _).mp hy) mv,d _ z,d _ o,d _ y,h0,h1,h2]
  apply main.trans
  constructor
  · rintro ⟨A,ha,p⟩
    exact ⟨A,ha,fun Y h => (aux Y (w.ultra.sub ha _ h)).mp (p _ h)⟩
  · rintro ⟨A,ha,p⟩
    exact ⟨A,ha,fun Y h => (aux Y (w.ultra.sub ha _ h)).mpr (p _ h)⟩

end IU1796.History
