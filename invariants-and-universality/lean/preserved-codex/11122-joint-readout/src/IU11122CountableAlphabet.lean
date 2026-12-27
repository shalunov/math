import IU11122FamilyRead

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

theorem pair_count (px : V.Product x y z) (cx : V.AtMost x V.omega)
    (cy : V.AtMost y V.omega) : V.AtMost z V.omega := by
  obtain ⟨w,pw⟩ := V.cartesian V.omega V.omega
  exact ZFCModel.trans (product_bound px pw cx cy) (V.omega_square pw)

theorem level_count (cx : V.AtMost x V.omega) :
    ∀ n, V.mem n V.omega → ∀ a, (∀ u, V.mem u a → V.sub u x ∧ V.Equinum u n) →
      V.AtMost a V.omega := by
  have ih := V.induct (push x (V.env V.omega))
    (fun s => ∀ a, (∀ u, V.mem u a → V.sub u (s 1) ∧ V.Equinum u (s 0)) →
      V.AtMost a (s 2)) (by sets16410)
  apply ih
  · intro a ha
    apply sub_bound (M := V)
    intro u hu
    obtain ⟨_,_,m,_⟩ := ha u hu
    have eq : u = V.empty := empty_bound (V := V) fun i hi =>
      (V.laws.empty_spec _ (m.2 _ hi).1).elim
    rw [eq]
    exact V.laws.infinity.1.1
  intro n _ step a ha
  obtain ⟨B,hB⟩ := V.cut (V.power x) (V.env n) (fun s => V.Equinum (s 0) (s 1))
    (by sets16410)
  have read (u) : V.mem u B ↔ V.sub u x ∧ V.Equinum u n :=
    (hB u).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  obtain ⟨T,hT⟩ := V.cartesian B x
  apply ZFCModel.trans (M := V) (B := T) _ (pair_count hT
    (step B fun u m => (read u).mp m) cx)
  obtain ⟨r,hr⟩ := V.relate a T (V.env x) (fun z => ∃ t i,
    z 1 = V.ordered t i ∧ ∀ v, V.mem v (z 0) ↔ V.mem v t ∨ v = i) (by int16410)
  apply disjoint_codes hr
  · intro u hu
    obtain ⟨sub,eq⟩ := ha u hu
    obtain ⟨i,t,mi,st,_,et,e⟩ := ProductSpace.remove_last (V := V) eq
    refine ⟨_,(hT _).mpr ⟨t,i,(read _).mpr ⟨fun v h => sub v (st v h),et⟩,sub _ mi,rfl⟩,
      t,i,rfl,?_⟩
    change ∀ v, V.mem v u ↔ _
    rw [← e]
    exact V.adjoin_iff _ _
  intro u v z _ _ _ h k
  obtain ⟨t,i,(e : z = V.ordered t i),hu⟩ := h
  obtain ⟨l,j,(d : z = V.ordered l j),hv⟩ := k
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e.symm.trans d)
  exact V.laws.ext _ _ fun w => (hu w).trans (hv w).symm

theorem finite_alphabet (cx : V.AtMost x V.omega) :
    ∃ A, V.AtMost A V.omega ∧ ∀ u, V.mem u A ↔ FiniteSubset V.toSets u x := by
  obtain ⟨A,hA⟩ := V.cut (V.power x) (V.env V.omega)
    (fun z => ∃ n, V.mem n (z 1) ∧ V.Equinum (z 0) n) (by sets16410)
  have read (u) : V.mem u A ↔ FiniteSubset V.toSets u x :=
    (hA u).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  obtain ⟨r,hr⟩ := V.relate V.omega A (V.env x) (fun z => V.Equinum (z 1) (z 0))
    (by sets16410)
  refine ⟨A,cover_bound (M := V) (r := r) ⟨V.omega_card,.inl rfl⟩
    (V.refl_bound V.omega) ?_ ?_,read⟩
  · intro u m
    obtain ⟨_,n,mn,eq⟩ := (read u).mp m
    exact ⟨n,mn,(hr.2 _ _ mn m).mpr eq⟩
  intro n mn B hB
  apply level_count cx n mn B
  intro u mu
  obtain ⟨ma,ut⟩ := (hB _).mp mu
  exact ⟨((read u).mp ma).1,(hr.2 _ _ mn ma).mp ut⟩

def Letter (V : ZFCModel.{0}) (J m u t : V.obj) :=
  V.mem m V.omega ∧ m ≠ V.empty ∧ FiniteSubset V.toSets u J ∧
  ∀ a, V.mem a t → ∃ i z, V.mem i m ∧ V.Map z u V.two ∧ a = V.ordered i z

def Book (V : ZFCModel.{0}) (J A : V.obj) :=
  V.Product V.omega V.omega J ∧ V.AtMost A V.omega ∧
    ∀ a, V.mem a A → ∃ m u t, a = V.ordered m (V.ordered u t) ∧ Letter V J m u t

theorem letter_finite (letter : Letter V J n u t) : FiniteSet V t := by
  obtain ⟨B,hB⟩ := V.map_space u V.two
  obtain ⟨T,hT⟩ := V.cartesian n B
  apply fin_sub (finite_prod (finite_num V letter.1) (finite_space letter.2.2.1.2 hB) hT)
  intro a ha
  obtain ⟨i,z,mi,mz,e⟩ := letter.2.2.2 _ ha
  exact (hT a).mpr ⟨i,z,mi,(hB _).mpr mz,e⟩

end
end IU11122
