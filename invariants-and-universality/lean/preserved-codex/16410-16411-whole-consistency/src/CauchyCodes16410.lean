import CauchyControl16410
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option maxRecDepth 15000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {G H : GroupCode M}
variable {Q d e u v w x y z : M.obj}

def RawCauchyR (M : ZFCModel.{0}) (o z d u : M.obj) : Prop :=
  ∀ i j, IsRadius M o z i j → ∃ a b, IsRadius M o z a b ∧
    ∀ m n k l x y, IsRadius M o z m n → IsRadius M o z k l →
      Compare M m n a b → Compare M k l a b →
      MulValues M u m n x → MulValues M u k l y → CutTest M d x y i j

theorem dRawCauchyR (M : ZFCModel.{0}) (o z d u : Nat) :
    M.D (fun s => RawCauchyR M (s o) (s z) (s d) (s u)) := by
  unfold RawCauchyR
  repeat first | apply dCutTest | apply dIsRadius | apply dCompare | apply dMulValues |
    apply D.both | apply D.some | apply D.every | apply D.imp

theorem val_test {A : M.obj} (P : M.Product M.omega M.omega Q) (F : M.Map u Q A)
    (r : Radius M) : MulValues M u r.num r.den x ↔ atR u r = x :=
  ⟨fun ⟨_,rfl,h⟩ => map_at F h,fun h => ⟨_,rfl,h ▸ (F.2 _ (rc_mem P r)).2⟩⟩

theorem cauchy_space (G : GroupCode M) (d : M.obj) (P : M.Product M.omega M.omega Q) :
    ∃ A, ∀ u, M.mem u A ↔ CauchyR G d Q u := by
  obtain ⟨F,h⟩ := M.map_space Q G.carrier
  obtain ⟨A,p⟩ := M.cut F (push M.omega (push M.empty (M.env d)))
    (fun s => RawCauchyR M (s 1) (s 2) (s 3) (s 0)) (dRawCauchyR M 1 2 3 0)
  change ∀ u, M.mem u A ↔ M.mem u F ∧ RawCauchyR M M.omega M.empty d u at p
  refine ⟨A,fun u => ?_⟩
  rw [p,h]
  constructor
  · rintro ⟨f,k⟩
    refine ⟨f,fun q => ?_⟩
    obtain ⟨_,_,w,g⟩ := k _ _ (radius_valid q)
    exact ⟨actual_radius w,fun r s lr ls => (cut_test_iff q _ _ _).mp
      (g _ _ _ _ _ _ (radius_valid r) (radius_valid s) ((compare_iff r _).mpr lr)
        ((compare_iff s _).mpr ls) ((val_test P f r).mpr rfl) ((val_test P f s).mpr rfl))⟩
  rintro ⟨f,k⟩
  refine ⟨f,fun i j w => ?_⟩
  obtain ⟨a,g⟩ := k (actual_radius w)
  refine ⟨_,_,radius_valid a,?_⟩
  intro m n l t x y vr vs lr ls ux uy
  let r := actual_radius vr
  let s := actual_radius vs
  rw [← (val_test P f r).mp ux,← (val_test P f s).mp uy]
  exact (cut_test_iff (actual_radius w) _ _ _).mpr
    (g r s ((compare_iff r a).mp lr) ((compare_iff s a).mp ls))

def RawLim (M : ZFCModel.{0}) (o z d u v i j : M.obj) : Prop :=
  ∃ a b, IsRadius M o z a b ∧ Compare M a b i j ∧ ¬Compare M i j a b ∧
    ∃ c h, IsRadius M o z c h ∧ ∀ m n x y, IsRadius M o z m n → Compare M m n c h →
      MulValues M u m n x → MulValues M v m n y → CutTest M d x y a b

theorem dRawLim (M : ZFCModel.{0}) (o z d u v i j : Nat) :
    M.D (fun s => RawLim M (s o) (s z) (s d) (s u) (s v) (s i) (s j)) := by
  unfold RawLim
  repeat first | apply dCutTest | apply dIsRadius | apply dCompare | apply dMulValues |
    apply D.both | apply D.neg | apply D.some | apply D.every | apply D.imp

theorem lim_graph (d A : M.obj) (P : M.Product M.omega M.omega Q)
    (R : ∀ u, M.mem u A ↔ CauchyR G d Q u) :
    ∃ L, ∀ u v, M.mem u A → M.mem v A → ∀ q : Radius M, q.small L u v ↔ LimSmall d u v q := by
  obtain ⟨B,b⟩ := M.cartesian A A
  obtain ⟨L,p⟩ := M.relate B Q (push M.omega (push M.empty (M.env d)))
    (fun s => ∃ u v i j, s 0 = M.ordered u v ∧ s 1 = M.ordered i j ∧
      RawLim M (s 2) (s 3) (s 4) u v i j)
    (by repeat first | apply dRawLim | apply D.orderedEq | apply D.both | apply D.some)
  change M.Rel B Q L (fun x y => ∃ u v i j, x = M.ordered u v ∧ y = M.ordered i j ∧
    RawLim M M.omega M.empty d u v i j) at p
  refine ⟨L,?_⟩
  intro u v hu hv q
  have U := ((R _).mp hu).1
  have V := ((R _).mp hv).1
  change M.atPair L (M.ordered u v) (rc q) ↔ _
  rw [p.2 _ _ ((b _).mpr ⟨_,_,hu,hv,rfl⟩) (rc_mem P q)]
  constructor
  · rintro ⟨_,_,_,_,a,h,_,_,ra,le,no,_,_,rt,k⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj a
    obtain ⟨rfl,rfl⟩ := ordered_inj h
    let r := actual_radius ra
    let t := actual_radius rt
    exact ⟨r,(compare_iff r q).mp le,fun l => no ((compare_iff q r).mpr l),t,fun s ls =>
      (cut_test_iff r _ _ _).mp (k _ _ _ _ (radius_valid s) ((compare_iff s t).mpr ls)
        ((val_test P U s).mpr rfl) ((val_test P V s).mpr rfl))⟩
  rintro ⟨a,le,no,t,k⟩
  refine ⟨_,_,_,_,rfl,rfl,_,_,radius_valid a,(compare_iff a q).mpr le,
    fun l => no ((compare_iff q a).mp l),_,_,radius_valid t,?_⟩
  intro i j x y vs ls ux vy
  let s := actual_radius vs
  rw [← (val_test P U s).mp ux,← (val_test P V s).mp vy]
  exact (cut_test_iff a _ _ _).mpr (k s ((compare_iff s t).mp ls))

end IU16410.DouchaMixed
