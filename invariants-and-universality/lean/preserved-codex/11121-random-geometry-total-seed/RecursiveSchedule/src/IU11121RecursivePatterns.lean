import IU11121RecursiveGuard
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

def Avoid (V : ZFCModel.{0}) (r s x y : V.obj) :=
  ∀ n a, V.mem n s → V.atPair r n a → ¬ V.atPair a x y

def Pattern (V : ZFCModel.{0}) (i A B r s t a : V.obj) :=
  ∀ x y, V.mem x i → V.mem y i →
    (V.atPair a x y ↔ (Clear V A t x ∧ Clear V B t y) ∧ Avoid V r s x y)

theorem pattern_ext (prod : Product V.toSets i b i b p d) (ha : V.mem a d) (he : V.mem e d)
    (pa : Pattern V i A B r s t a) (pe : Pattern V i A B r s t e) : a = e := by
  have sub := fun z hz => (V.laws.power_spec _ _).mp (prod.2.1.1 z hz)
  apply V.laws.ext
  intro z
  by_cases h : V.mem z p
  · obtain ⟨x,y,hx,hy,rfl⟩ := (prod.1 _).mp h
    exact (pa _ _ hx hy).trans (pe _ _ hx hy).symm
  exact iff_of_false (mt (sub _ ha _) h) (mt (sub _ he _) h)

theorem guard_pattern (ga : ∀ x, V.mem x i → (V.mem x a ↔ Clear V A t x))
    (gb : ∀ y, V.mem y i → (V.mem y b ↔ Clear V B t y))
    (pr : ProdSet V.toSets a b p) : Pattern V i A B r V.empty t p := by
  intro x y hx hy
  exact (prod_mem pr).trans ((and_congr (ga _ hx) (gb _ hy)).trans
    (and_iff_left (show Avoid V r V.empty x y from fun _ _ m => (V.laws.empty_spec _ m).elim)).symm)

theorem avoid_adjoin (sol : Solution V i d A B C r) (ma : V.atPair r n a) :
    Avoid V r (V.adjoin s n) x y ↔ Avoid V r s x y ∧ ¬ V.atPair a x y := by
  refine ⟨fun h => ⟨fun _ _ m => h _ _ ((V.adjoin_iff _ _ _).mpr (.inl m)),
    h _ _ ((V.adjoin_iff _ _ _).mpr (.inr rfl)) ma⟩,?_⟩
  rintro ⟨h,l⟩ m e hm he
  rcases (V.adjoin_iff _ _ _).mp hm with v|rfl
  · exact h _ _ v he
  exact (sol.2.1 _ _ _ ma he) ▸ l

theorem pattern (law : Law V i b μ p d ρ) (sol : Solution V i d A B C r)
    (ra : Rays V i A) (rb : Rays V i B)
    (fs : FiniteSubset V.toSets s V.omega) (ft : FiniteSubset V.toSets t V.omega) :
    ∃ a, V.mem a d ∧ Pattern V i A B r s t a := by
  obtain ⟨H,hH⟩ := V.cut (V.power V.omega)
    (push i (push A (push B (push r (push t (V.env d))))))
    (fun z => ∃ a, V.mem a (z 6) ∧ Pattern V (z 1) (z 2) (z 3) (z 4) (z 0) (z 5) a)
    (by unfold Pattern Clear Below Avoid; sets16410)
  have rule (u) : V.mem u H ↔ V.sub u V.omega ∧ ∃ a, V.mem a d ∧ Pattern V i A B r u t a :=
    (hH _).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  obtain ⟨_,hx,px⟩ := peak ra law.1.1.1 ft
  obtain ⟨_,hy,py⟩ := peak rb law.1.1.1 ft
  obtain ⟨a,ha,ga,_⟩ := guard law.1 hx px
  obtain ⟨e,he,ge,_⟩ := guard law.1 hy py
  obtain ⟨w,pr⟩ := V.cartesian a e
  have full := law.2.1.2.2.1 _ ⟨_,_,ha,he,pr⟩
  have nil := (rule V.empty).mpr ⟨fun _ m => (V.laws.empty_spec _ m).elim,
    _,full,guard_pattern ga ge pr⟩
  refine ((rule _).mp (finite_induction H nil ?_ fs)).2
  intro u n fu hn _ hu
  obtain ⟨_,v,mv,pv⟩ := (rule _).mp hu
  obtain ⟨z,nz⟩ := sol.1 n hn
  obtain ⟨l,dl⟩ := difference V.laws v z
  have ml := law.2.1.2.1.2.2.1 _ _ _ mv (sol.2.2 _ _ nz).1 dl
  refine (rule _).mpr ⟨fun x m =>
    ((V.adjoin_iff _ _ _).mp m).elim (fu.1 x) (fun e => e.symm ▸ hn),_,ml,?_⟩
  intro x y mx my
  have h : V.atPair l x y ↔ V.atPair v x y ∧ ¬ V.atPair z x y := dl _
  rw [h,pv _ _ mx my,avoid_adjoin sol nz,and_assoc]

end
end IU11121.Spectra.Recursive
