import IU11121Ultra
/-! Induction over all subsets in bijection with a member of the
model's omega. The induction predicate is a ground set. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}

theorem empty_bound (h : V.sub a V.empty) : a = V.empty :=
  sub_eq (V := V) h (fun i hi => (V.laws.empty_spec i hi).elim)

theorem finite_zero (V : ZFCModel.{0}) (j : V.obj) : FiniteSubset V.toSets V.empty j := by
  have sm := V.refl_bound V.empty
  exact ⟨fun i hi => (V.laws.empty_spec i hi).elim,_,V.laws.infinity.1.1,antisymm sm sm⟩

theorem remove_last (e : V.Equinum s (V.succ n)) :
    ∃ i t, V.mem i s ∧ V.sub t s ∧ ¬ V.mem i t ∧ V.Equinum t n ∧ V.adjoin t i = s := by
  obtain ⟨f,m,inj,onto⟩ := e
  obtain ⟨i,hi,eq⟩ := onto n ((V.mem_succ _ _).mpr (.inr rfl))
  obtain ⟨t,h⟩ := V.cut s (V.env i) (fun z => ¬z 0 = z 1) (by int16410)
  have read (z) : V.mem z t ↔ V.mem z s ∧ z ≠ i := h z
  have sub : V.sub t s := fun z hz => ((read _).mp hz).1
  have bound (z) (hz : V.mem z t) : V.mem (V.app f z) n :=
    ((V.mem_succ _ _).mp (m.2 z (sub _ hz)).1).resolve_right
      fun p => ((read _).mp hz).2 (inj _ _ (sub _ hz) hi (p.trans eq.symm))
  obtain ⟨g,mg,ev⟩ := restrict_map (V := V) m sub
  refine ⟨i,t,hi,sub,fun p => ((read _).mp p).2 rfl,
    ⟨g,⟨mg.1,fun z hz => ⟨(ev _ hz).symm ▸ bound _ hz,(mg.2 _ hz).2⟩⟩,
    fun z w hz hw p => inj _ _ (sub _ hz) (sub _ hw)
      ((ev _ hz).symm.trans (p.trans (ev _ hw))),?_⟩,?_⟩
  · intro y hy
    obtain ⟨z,hz,zy⟩ := onto y ((V.mem_succ _ _).mpr (.inl hy))
    have mzt : V.mem z t := (read _).mpr ⟨hz,fun p =>
      not_self V n ((zy.symm.trans ((congrArg (V.app f) p).trans eq)) ▸ hy)⟩
    exact ⟨z,mzt,(ev _ mzt).trans zy⟩
  · apply V.laws.ext
    intro z
    rw [V.adjoin_iff,read]
    exact ⟨fun a => a.elim And.left (fun e => e.symm ▸ hi),
      fun p => (Classical.em (z=i)).elim Or.inr fun n => .inl ⟨p,n⟩⟩

theorem finite_induction (B : V.obj) (h0 : V.mem V.empty B)
    (step : ∀ t i, FiniteSubset V.toSets t j → V.mem i j → ¬ V.mem i t →
      V.mem t B → V.mem (V.adjoin t i) B)
    (fin : FiniteSubset V.toSets u j) : V.mem u B := by
  have ind := V.induct (push j (V.env B))
    (fun z => ∀ s, V.sub s (z 1) → V.Equinum s (z 0) → V.mem s (z 2))
    (by sets16410)
  have h : ∀ n, V.mem n V.omega → ∀ s, V.sub s j → V.Equinum s n → V.mem s B := by
    apply ind
    · rintro s _ ⟨f,m,_⟩
      have e := empty_bound (V := V) (a := s)
        (fun z h => (V.laws.empty_spec _ (m.2 z h).1).elim)
      exact e.symm ▸ h0
    · intro n hn ih a sub e
      obtain ⟨i,t,hi,ts,no,te,eq⟩ := remove_last (V := V) e
      have tj := join_sub (V := V) ts sub
      exact eq ▸ step t i ⟨tj,n,hn,te⟩ (sub _ hi) no (ih t tj te)
  obtain ⟨sub,n,hn,e⟩ := fin
  exact h n hn u sub e

theorem finite_join (a : FiniteSubset V.toSets u j) (d : FiniteSubset V.toSets v j) :
    ∃ w, FiniteSubset V.toSets w j ∧ V.sub u w ∧ V.sub v w := by
  obtain ⟨B,h⟩ := V.cut (V.power j) (push j (push u (V.env V.omega)))
    (fun z => ∃ w, (V.sub w (z 1) ∧ ∃ n, V.mem n (z 3) ∧ V.Equinum w n) ∧
      V.sub (z 2) w ∧ V.sub (z 0) w) (by sets16410)
  have read (t) : V.mem t B ↔ V.sub t j ∧
      ∃ w, FiniteSubset V.toSets w j ∧ V.sub u w ∧ V.sub t w :=
    (h t).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  have empty (z) (hz : V.mem z V.empty) : False := V.laws.empty_spec _ hz
  have base := (read _).mpr ⟨fun z h => (empty z h).elim,u,a,fun _ h => h,
    fun z h => (empty z h).elim⟩
  suffices vB : V.mem v B from ((read _).mp vB).2
  refine finite_induction (V := V) B base ?_ d
  intro t i _ ij _ tb
  obtain ⟨tj,w,hw,uw,tw⟩ := (read _).mp tb
  have ad {r} (rj : V.sub r j) : V.sub (V.adjoin r i) j := fun z hz =>
    ((V.adjoin_iff _ _ _).mp hz).elim (rj z) (fun e => e.symm ▸ ij)
  refine (read _).mpr ⟨ad tj,?_⟩
  by_cases iw : V.mem i w
  · exact ⟨w,hw,uw,fun z hz =>
      ((V.adjoin_iff _ _ _).mp hz).elim (tw z) (fun e => e.symm ▸ iw)⟩
  exact ⟨_,⟨ad hw.1,finite_adjoin (M := V) hw.2 iw⟩,
    fun z hz => (V.adjoin_iff _ _ _).mpr (.inl (uw z hz)),
    fun z hz => (V.adjoin_iff _ _ _).mpr (((V.adjoin_iff _ _ _).mp hz).imp_left (tw z))⟩

end IU11121.ProductSpace
