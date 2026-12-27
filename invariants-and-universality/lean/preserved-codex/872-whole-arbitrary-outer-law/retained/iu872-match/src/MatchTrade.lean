import DyadicAE
import Statement872

/-!
Transport of finite-window prices by a partial matching. Matched positions
exchange values and unmatched positions retain their original values.
The exchange is its own inverse and is internal to the structure.
-/
namespace IU872.ZF.Ops
universe u
variable {V : Type u} (M : Ops V)

/-- Copy matched values across r, retaining a elsewhere. -/
def ReadAcross (r a b x : V) : Prop :=
  (∀ i j, M.App r i j → ∀ v, M.App x i v ↔ M.App b j v) ∧
  ∀ i, (¬ ∃ j, M.App r i j) → ∀ v, M.App x i v ↔ M.App a i v

namespace Model
variable {M} (h : M.Model)
set_option maxHeartbeats 2500000

theorem read_across {r K L a b X : V}
    (fr : ∀ i j k, M.App r i j → M.App r i k → j = k)
    (typed : M.Sub r (h.prod K L)) (fa : M.IsFun a K X) (fb : M.IsFun b L X) :
    ∃ x, M.IsFun x K X ∧ M.ReadAcross r a b x := by
  let R := fun i v => (∃ j, M.App r i j ∧ M.App b j v) ∨
    (¬ ∃ j, M.App r i j) ∧ M.App a i v
  have cross {i j v} (ij : M.App r i j) : R i v ↔ M.App b j v := by
    constructor
    · rintro (⟨l,il,lv⟩|⟨n,_⟩)
      · exact fr _ _ _ il ij ▸ lv
      · exact (n ⟨_,ij⟩).elim
    · exact fun jv => .inl ⟨_,ij,jv⟩
  have stay {i v} (n : ¬ ∃ j, M.App r i j) : R i v ↔ M.App a i v := by
    constructor
    · rintro (⟨j,ij,_⟩|⟨_,iv⟩)
      · exact (n ⟨_,ij⟩).elim
      · exact iv
    · exact fun iv => .inr ⟨n,iv⟩
  have tot (i) (hi : M.E i K) : ∃ v, M.E v X ∧ R i v ∧
      ∀ w, M.E w X → R i w → w = v := by
    by_cases m : ∃ j, M.App r i j
    · obtain ⟨j,ij⟩ := m
      obtain ⟨v,hv,jv,u⟩ := fb.2 _ (h.op_mem.mp (typed _ ij)).2
      exact ⟨v,hv,(cross ij).mpr jv,fun _ _ w => u _ ((cross ij).mp w)⟩
    · obtain ⟨v,hv,iv,u⟩ := fa.2 _ hi
      exact ⟨v,hv,(stay m).mpr iv,fun _ _ w => u _ ((stay m).mp w)⟩
  obtain ⟨x,fx,ex⟩ := h.function _ _ R (by unfold R; zf_form) tot
  refine ⟨x,fx,?_,?_⟩
  · intro i j ij v
    exact ⟨fun xv => (cross ij).mp ((ex _ _).mp xv).2.2,fun jv =>
      (ex _ _).mpr ⟨(h.op_mem.mp (typed _ ij)).1,(h.app_mem fb jv).2,(cross ij).mpr jv⟩⟩
  · intro i n v
    exact ⟨fun xv => (stay n).mp ((ex _ _).mp xv).2.2,fun iv =>
      (ex _ _).mpr ⟨(h.app_mem fa iv).1,(h.app_mem fa iv).2,(stay n).mpr iv⟩⟩

include h in
theorem read_across_unique {r K a b X x y : V}
    (fx : M.IsFun x K X) (fy : M.IsFun y K X)
    (rx : M.ReadAcross r a b x) (ry : M.ReadAcross r a b y) : x = y := by
  apply h.fun_ext fx fy
  intro i _ v xv
  by_cases m : ∃ j, M.App r i j
  · obtain ⟨j,ij⟩ := m
    exact (ry.1 _ _ ij _).mpr ((rx.1 _ _ ij _).mp xv)
  · exact (ry.2 _ m _).mpr ((rx.2 _ m _).mp xv)

theorem read_across_inverse {r s a b x y : V}
    (rev : ∀ i j, M.App s j i ↔ M.App r i j)
    (rx : M.ReadAcross r a b x) (ry : M.ReadAcross s b a y) :
    M.ReadAcross r x y a ∧ M.ReadAcross s y x b :=
  ⟨⟨fun i j ij v => (ry.1 j i ((rev i j).mpr ij) v).symm,
    fun i n v => (rx.2 i n v).symm⟩,
   ⟨fun j i ji v => (rx.1 i j ((rev i j).mp ji) v).symm,
    fun j n v => (ry.2 j n v).symm⟩⟩

private theorem match_trade_injection {K L B F P r s g : V}
    (fr : ∀ i j k, M.App r i j → M.App r i k → j = k)
    (tr : M.Sub r (h.prod K L))
    (fs : ∀ i j k, M.App s i j → M.App s i k → j = k)
    (ts : M.Sub s (h.prod L K))
    (rev : ∀ i j, M.App s j i ↔ M.App r i j)
    (sub : M.Sub B (h.space K M.two))
    (carry : ∀ a b y, M.E a B → M.IsFun y L M.two → M.ReadAcross s b a y → M.E y F)
    (inj : M.Injects g (h.prod P F) (h.space L M.two)) :
    ∃ t, M.Injects t (h.prod (h.prod P B) (h.space L M.two))
      (h.prod (h.space K M.two) (h.space L M.two)) := by
  let D := h.prod (h.prod P B) (h.space L M.two)
  let C := h.prod (h.space K M.two) (h.space L M.two)
  let R := fun i j => ∃ p a b x y v,
    i = M.op (M.op p a) b ∧ j = M.op x v ∧ M.E y (h.space L M.two) ∧
    M.ReadAcross r a b x ∧ M.ReadAcross s b a y ∧ M.App g (M.op p y) v
  have dec : M.FO (fun t : V × V => R t.1 t.2) := by
    unfold R ReadAcross
    zf_form
  have tot (i) (hi : M.E i D) :
      ∃ j, M.E j C ∧ R i j ∧ ∀ k, M.E k C → R i k → k = j := by
    obtain ⟨pa,b,hpa,hb,rfl⟩ := h.prod_iff.mp hi
    obtain ⟨p,a,hp,ha,rfl⟩ := h.prod_iff.mp hpa
    have fa := h.space_iff.mp (sub _ ha)
    have fb := h.space_iff.mp hb
    obtain ⟨x,fx,rx⟩ := h.read_across fr tr fa fb
    obtain ⟨y,fy,ry⟩ := h.read_across fs ts fb fa
    obtain ⟨v,hv,gv,uv⟩ := inj.1.2 _ (h.op_mem.mpr ⟨hp,carry _ _ _ ha fy ry⟩)
    refine ⟨_,h.op_mem.mpr ⟨h.space_iff.mpr fx,hv⟩,
      ⟨p,a,b,x,y,v,rfl,rfl,h.space_iff.mpr fy,rx,ry,gv⟩,?_⟩
    rintro _ hk ⟨p',a',b',x',y',v',e,rfl,hy',rx',ry',gv'⟩
    obtain ⟨epa,eb⟩ := h.op_inj.mp e
    obtain ⟨ep,ea⟩ := h.op_inj.mp epa
    subst p' a' b'
    have fx' := h.space_iff.mp (h.op_mem.mp hk).1
    have ey := h.read_across_unique (h.space_iff.mp hy') fy ry' ry
    subst y'
    exact h.op_inj.mpr ⟨h.read_across_unique fx' fx rx' rx,uv _ gv'⟩
  obtain ⟨t,ft,et⟩ := h.function D C R dec tot
  refine ⟨t,ft,?_⟩
  intro i j k ik jk
  obtain ⟨hi,_,p,a,b,x,y,v,rfl,rfl,_,rx,ry,gv⟩ := (et _ _).mp ik
  obtain ⟨hj,_,p',a',b',x',y',v',rfl,e,_,rx',ry',gv'⟩ := (et _ _).mp jk
  obtain ⟨ex,ev⟩ := h.op_inj.mp e
  subst x' v'
  obtain ⟨ep,ey⟩ := h.op_inj.mp (inj.2 _ _ _ gv gv')
  subst p' y'
  obtain ⟨hpa,hb⟩ := h.op_mem.mp hi
  obtain ⟨hpa',hb'⟩ := h.op_mem.mp hj
  have fa := h.space_iff.mp (sub _ (h.op_mem.mp hpa).2)
  have fa' := h.space_iff.mp (sub _ (h.op_mem.mp hpa').2)
  obtain ⟨ra,rb⟩ := read_across_inverse rev rx ry
  obtain ⟨ra',rb'⟩ := read_across_inverse rev rx' ry'
  exact h.op_inj.mpr ⟨h.op_inj.mpr ⟨rfl,h.read_across_unique fa fa' ra ra'⟩,
    h.read_across_unique (h.space_iff.mp hb) (h.space_iff.mp hb') rb rb'⟩

/-- A charge that transfers under agreement on the matched coordinates
has the same price bound on the source window. -/
theorem match_price {K L B F k : V} (dk : h.DFin K) (dl : h.DFin L)
    (rel : V → V → Prop) (fo : M.FO (fun t : V × V => rel t.1 t.2))
    (left : ∀ i j j', rel i j → rel i j' → j = j')
    (right : ∀ i i' j, rel i j → rel i' j → i = i')
    (sub : M.Sub B (h.space K M.two))
    (carry : ∀ a y, M.E a B → M.IsFun y L M.two →
      (∀ i j, M.E i K → M.E j L → rel i j → ∀ v, M.App a i v ↔ M.App y j v) → M.E y F)
    (price : M.DPrice k F (h.space L M.two)) : M.DPrice k B (h.space K M.two) := by
  obtain ⟨r,tr,er⟩ := h.graph K L rel fo
  obtain ⟨s,ts,es⟩ := h.graph L K (fun j i => M.App r i j) (by zf_form)
  have rev (i j) : M.App s j i ↔ M.App r i j := by
    refine ⟨fun ji => ((es _ _).mp ji).2.2,?_⟩
    intro ij
    obtain ⟨hi,hj,_⟩ := (er _ _).mp ij
    exact (es _ _).mpr ⟨hj,hi,ij⟩
  have fr (i j j') (ij : M.App r i j) (ij' : M.App r i j') : j = j' :=
    left i j j' ((er _ _).mp ij).2.2 ((er _ _).mp ij').2.2
  have fs (j i i') (ji : M.App s j i) (ji' : M.App s j i') : i = i' :=
    right i i' j ((er _ _).mp ((rev _ _).mp ji)).2.2 ((er _ _).mp ((rev _ _).mp ji')).2.2
  have transfer (a b y) (ha : M.E a B) (fy : M.IsFun y L M.two)
      (ry : M.ReadAcross s b a y) : M.E y F := by
    refine carry _ _ ha fy ?_
    intro i j hi hj ij v
    exact (ry.1 j i ((rev _ _).mpr ((er _ _).mpr ⟨hi,hj,ij⟩)) v).symm
  obtain ⟨_,inj⟩ := h.dprice_iff.mp price
  obtain ⟨_,lift⟩ := h.match_trade_injection fr tr fs ts rev sub transfer inj
  obtain ⟨t,ft,_⟩ := h.const_fun L h.zero_bit
  exact h.dprice_iff.mpr (h.dyadic_cancel (h.df_space dk) (h.df_space dl)
    ⟨t,h.space_iff.mpr ft⟩ lift)

end Model
end IU872.ZF.Ops
