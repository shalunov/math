import IU13BNativeMSOldStageBank

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Large
variable {M : ZFCModel.{0}}

theorem old_label_bank_reads_all_receiving_rosters
    {κ F π i q T d J V : M.obj}
    (word : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (grid : Grid M π) (pair : Pairing M q)
    (jm : M.Map J M.omega V)
    (pow : ∀ n, M.mem n M.omega →
      PowerScope M n κ (M.app J n) ∧ LargePred M (M.app J n) (IncreasingWord M n) ∧
      ∃ X, (∀ t, M.mem t X ↔ M.Map t n κ) ∧ PowerFilter M X (M.app J n)) :
    ∃ H Keys A B Z Stock G, M.Map H M.omega M.omega ∧
      M.Product M.omega (M.power M.omega) Keys ∧ M.Map A Keys (M.power F) ∧
      M.Map B Keys (M.power Z) ∧ M.Map G Keys Stock ∧
    ∀ (E : ZFCModel.{0}) (e : Inclusion M E)
      {n : M.obj} {a Q R C D : E.obj}, M.mem n M.omega →
      PassingWords E (e.j F) (e.j π) (e.j i) (e.j q) (e.j T)
        E.omega E.empty a E.empty E.empty Q →
      E.Rel Q Q R (KBLtWord E) →
      NumberCut E Q (e.j d) (e.j n) C → OrderCut E R C D →
      ∃ u, M.sub u (M.app H n) ∧ same E (e.j (M.app H n)) a (e.j u) ∧
        C = e.j (M.app A (M.ordered n u)) ∧ D = e.j (M.app B (M.ordered n u)) ∧
        PackStage M κ M.omega J (M.app A (M.ordered n u))
          (M.app B (M.ordered n u)) (M.app G (M.ordered n u)) := by
  obtain ⟨H,hm,lift⟩ := full_rejection_numbered_roster_is_old (i := i) (q := q) (T := T) word dm di grid pair
  obtain ⟨Keys,A,B,Z,Stock,G,prod,am,bm,gm,bank⟩ :=
    old_full_rejection_label_bank (q := q) (i := i) (T := T) word dm di jm pow
  refine ⟨H,Keys,A,B,Z,Stock,G,hm,prod,am,bm,gm,?_⟩
  intro E e n a Q R C D nw p r c d'
  obtain ⟨u,Q₀,R₀,A₀,B₀,hu,reading,pOld,rOld,cut,ord,cOld,dOld⟩ := lift E e nw p r c d'
  have ur : real M u := (M.laws.power_spec _ _).mpr
    (fun t tu => M.omega_ord.1 _ (hm.2 _ nw).1 _ (hu _ tu))
  obtain ⟨raw,rawOrd,pkg⟩ := bank _ _ nw ur
  have nRead t : M.mem t (M.app A (M.ordered n u)) ↔ M.mem t A₀ :=
    (raw t).trans ((and_congr (def_ms_passing_exact pOld) Iff.rfl).trans (cut t).symm)
  have eqA := M.laws.ext _ _ nRead
  have eqB : M.app B (M.ordered n u) = B₀ := by
    apply M.laws.ext
    intro t
    refine (rawOrd t).trans (Iff.trans ?_ (ord t).symm)
    constructor
    · rintro ⟨x,y,xa,ya,z,xy⟩
      have xa' := (nRead _).mp xa
      have ya' := (nRead _).mp ya
      exact ⟨x,y,xa',ya',z,(rOld.2 _ _ ((cut _).mp xa').1 ((cut _).mp ya').1).mpr (def_kb_iff.mp xy)⟩
    · rintro ⟨x,y,xa,ya,z,xy⟩
      exact ⟨x,y,(nRead _).mpr xa,(nRead _).mpr ya,z,
        def_kb_iff.mpr ((rOld.2 _ _ ((cut _).mp xa).1 ((cut _).mp ya).1).mp xy)⟩
  exact ⟨u,hu,reading,cOld.trans (congrArg e.j eqA).symm,
    dOld.trans (congrArg e.j eqB).symm,pkg⟩

end IU13B1.NativeProjection
