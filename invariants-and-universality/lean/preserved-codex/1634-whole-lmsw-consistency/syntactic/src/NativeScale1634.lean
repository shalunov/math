import ProofGround1634
import BinaryObstruction1634
import AlephUnique16410
import OmegaCard16410

/-! Select the actual internal cardinal parameters of the preparations in
the countable GCH ground. In particular the high parameter is the successor
of aleph-omega, not the larger distinguished constant K. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1634.Native
open IU16410 IU16410.ZFCModel

variable (V : ZFCModel.{0})

theorem limit_exists : ∃ l, V.IsAleph V.omega l := by
  obtain ⟨hk,f,hf,inc,ran⟩ := V.laws.K_spec
  have h := V.laws.omegaOne_spec.2.1
  have sub := V.laws.omegaOne_spec.1.1.1 _ h
  let l := V.app f V.omega
  have hl : V.mem l V.K ∧ V.InfiniteCard l := (ran l).mpr ⟨_,h,rfl⟩
  obtain ⟨g,r⟩ := V.defineRel V.omega l (fun i j => V.atPair f i j) (by slots1634)
  have u (i) (hi : V.mem i V.omega) : V.mem (V.app f i) l :=
    (inc i V.omega (sub _ hi) h).mp hi
  obtain ⟨gm,w⟩ := r.map fun i hi =>
    ⟨_,u i hi,(hf.2 _ (sub _ hi)).2,fun _ _ p => (map_at hf p).symm⟩
  have eq (i) (hi : V.mem i V.omega) : V.app f i = V.app g i := map_at hf (w i hi)
  refine ⟨l,hl.2,g,gm,?_,?_⟩
  · intro i j hi hj
    rw [← eq _ hi,← eq _ hj]
    exact inc i j (sub _ hi) (sub _ hj)
  · intro c
    constructor
    · rintro ⟨hc,k⟩
      obtain ⟨i,hi,rfl⟩ := (ran c).mp ⟨hk.1.1.1 _ hl.1 _ hc,k⟩
      have iω := (inc i V.omega hi h).mpr hc
      exact ⟨i,iω,(eq _ iω).symm⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨(gm.2 _ hi).1,((ran _).mpr ⟨i,sub _ hi,eq i hi⟩).2⟩

structure Scale where
  l : V.obj
  c : V.obj
  t : V.obj
  limit : V.IsAleph V.omega l
  first : V.Equinum (V.power V.omega) V.omegaOne
  second : V.Equinum (V.power V.omegaOne) V.omegaTwo
  third : V.Next V.omegaTwo c ∧ V.Equinum (V.power V.omegaTwo) c
  high : V.Next l t ∧ V.Equinum (V.power l) t

theorem levels (h : V.GCH) : Nonempty (Scale V) := by
  have one := V.laws.omegaOne_spec
  have two := V.laws.omegaTwo_spec
  obtain ⟨l,hl⟩ := limit_exists V
  obtain ⟨a,ha,pa⟩ := h V.omega ⟨V.omega_card,.inl rfl⟩
  obtain ⟨b,hb,pb⟩ := h V.omegaOne ⟨one.1,.inr one.2.1⟩
  obtain ⟨c,hc⟩ := h V.omegaTwo ⟨two.1,.inr (two.1.1.1 _ two.2.1 _ one.2.1)⟩
  obtain ⟨t,ht⟩ := h l hl.1
  rw [next_unique ha one] at pa
  rw [next_unique hb two] at pb
  exact ⟨⟨l,c,t,hl,pa,pb,hc,ht⟩⟩

theorem scale_of_consistency (h : Syntax.Con Syntax.zfc) :
    ∃ M : ZFCModel.{0}, CountableModel M ∧ M.GCH ∧ Nonempty (Scale M) := by
  obtain ⟨M,n,g⟩ := Syntax.proof_ground h
  exact ⟨M,n,g,levels M g⟩

end IU1634.Native
