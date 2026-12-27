import TripleFinite16410
import TriplePowers16410
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410.Vec
open ZFCModel Modulus Triple
universe u
variable {M : ZFCModel.{u}} {P : Modulus M} {θ : M.obj} {E : Axes P θ}
namespace Realizes
variable (J : Realizes E)

theorem central (a : P.R) : J.G.central (center E a).code := by
  refine ⟨J.carrier.on _,?_⟩
  intro y u
  obtain ⟨b,rfl⟩ := (J.carrier _).mp u
  rw [J.mul,J.mul,Triple.central]

theorem derived :
    ∃ D, J.G.subgroup D ∧ M.AtMost D P.p.val ∧
      (∀ z, M.mem z D → J.G.central z) ∧
        ∀ x y, M.mem x J.G.carrier → M.mem y J.G.carrier → M.mem (J.G.comm x y) D := by
  obtain ⟨D,e⟩ := M.defineSet J.G.carrier
    (fun u => ∃ c : P.R, u=encode (0 : Vec P θ) (0 : Dual P θ) c)
    (by unfold encode; vec16410)
  have sub : M.sub D J.G.carrier := fun _ t => ((e _).mp t).1
  have test (x) : M.mem x D ↔ ∃ c, x=(center E c).code :=
    (e x).trans ⟨And.right,fun ⟨c,p⟩ => ⟨p.symm ▸ J.carrier.on (center E c),c,p⟩⟩
  have inD (a : Triple E) (x : a.x=0) (y : a.y=0) : M.mem a.code D :=
    (test _).mpr ⟨a.z,congrArg Triple.code (Triple.ext x y rfl)⟩
  refine ⟨D,⟨sub,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [J.unit]; exact inD _ rfl rfl
  · intro x p
    obtain ⟨c,rfl⟩ := (test _).mp p
    rw [J.inv]
    exact inD _ (neg_zero) (neg_zero)
  · intro x y p q
    obtain ⟨c,rfl⟩ := (test _).mp p
    obtain ⟨d,rfl⟩ := (test _).mp q
    rw [J.mul]
    exact inD _ (zero_add _) (zero_add _)
  · obtain ⟨r,w⟩ := M.defineRel D P.p.val (fun x z =>
      x=M.ordered (0 : Vec P θ).code (M.ordered (0 : Dual P θ).code z)) (by ev16410)
    apply disjoint_codes w
    · intro x p
      obtain ⟨c,rfl⟩ := (test _).mp p
      exact ⟨_,c.lt,rfl⟩
    · exact fun _ _ _ _ _ _ a b => a.trans b.symm
  · intro x p
    obtain ⟨c,rfl⟩ := (test _).mp p
    exact J.central _
  · intro x y p q
    obtain ⟨a,rfl⟩ := (J.carrier _).mp p
    obtain ⟨b,rfl⟩ := (J.carrier _).mp q
    unfold GroupCode.comm
    rw [J.inv,J.inv,J.mul,J.mul,J.mul]
    apply inD
    · rw [mul_x,mul_x,mul_x,inv_x,inv_x,←neg_add,add_neg_cancel]
    · rw [mul_y,mul_y,mul_y,inv_y,inv_y,←neg_add,add_neg_cancel]

def column (E : Axes P θ) (i) (m : M.mem i θ) : Triple E :=
  ⟨0,evalCol P θ i,0,E.L.zero,E.col _ m⟩

theorem col_codes : ∃ f, M.Map f θ J.G.carrier ∧
    ∀ i, ∀ u : M.mem i θ, M.ev f i=(column E i u).code := by
  obtain ⟨f,k,e⟩ := M.func θ J.G.carrier
    (fun i => encode 0 (evalCol P θ i) 0)
    (by unfold encode; have a := evalCol_def P θ; vec16410)
    (fun i u => J.carrier.on (column E i u))
  exact ⟨f,k,fun i u => e i u⟩

theorem size : M.Equinum J.G.carrier θ := by
  obtain ⟨f,m,e⟩ := J.col_codes
  refine antisymm J.small ⟨f,m,?_⟩
  intro i j u v h
  have w : (column E i u).code=(column E j v).code := by
    rw [←e i u,←e j v,ev_map m u,ev_map m v,h]
  exact col_inj P u v (encode_inj w).2.1

theorem profile (p : Prime M P.p.val) : J.G.Profile θ P.p.val := by
  refine ⟨J.size,J.local_finite,J.derived,?_⟩
  intro x u
  obtain ⟨a,rfl⟩ := (J.carrier _).mp u
  exact J.exponent p a
end Realizes
end IU16410.Vec
