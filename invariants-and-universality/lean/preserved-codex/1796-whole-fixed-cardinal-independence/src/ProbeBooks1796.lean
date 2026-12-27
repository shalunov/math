import ProbeTables1796
import HostClasses1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {S s t V B F : M.obj} {G : GroupCode M}

theorem local_probe (cp : M.CountablePower M.K) (w : Rows M M.K S)
    (weight : WeightLE G s M.K) (a : Metrizable G s ∨ HausdorffSIN G s)
    (v : M.mem V s) (e : M.mem G.id V) :
    ∃ R, M.mem R (M.power S) ∧ CoversProbe M G.carrier G.mul G.id M.empty M.omega M.K s V R := by
  rcases a with m|h
  · obtain ⟨_,g⟩ := metrize G m
    obtain ⟨i,k,l⟩ := point_bound G cp weight g
    obtain ⟨R,r,j⟩ := probe_table (H := G) w k l V
    refine ⟨_,r,V,i,v,e,k,?_⟩
    intro n a b c hn ma u mc z
    have q := j _ _ _ _ hn ma ((raw_word_value G hn ma).mp u) mc z
    exact ⟨q.mpr,q.mp⟩
  obtain ⟨A,_,_,j⟩ := IU16411.Top.factors M G s h weight
  obtain ⟨i,_,t,q,U,m,u,f,c,d,b,y⟩ := j _ v e
  have mh : Metrizable (A.entry i) t :=
    ⟨m.toGroupTopology,m.hausdorff,m.firstCountable _ (A.entry i).unit_mem⟩
  obtain ⟨_,g⟩ := metrize _ mh
  obtain ⟨W,z,k,l⟩ := c U d _ G.unit_mem (by rw [f.2.1]; exact b)
  exact quotient_probe w f (point_bound _ cp u g) z k l y

def ProbeBook (M : ZFCModel.{0}) (A m e O ω K s F : M.obj) :=
  ∀ U, M.mem U s → M.mem e U → ∃ i R, M.mem i K ∧ M.atPair F i R ∧
    CoversProbe M A m e O ω K s U R

theorem dBook (M : ZFCModel.{0}) (a m e o w k s f : Nat) :
    M.D (fun u => ProbeBook M (u a) (u m) (u e) (u o) (u w) (u k) (u s) (u f)) := by
  unfold ProbeBook
  repeat first | apply dProbe | apply D.atom | apply D.atPair | apply D.both |
    apply D.imp | apply D.some | apply D.every

theorem probe_book (cp : M.CountablePower M.K) (w : Rows M M.K S)
    (weight : WeightLE G s M.K) (a : Metrizable G s ∨ HausdorffSIN G s) :
    ∃ F, M.Map F M.K (M.power S) ∧ ProbeBook M G.carrier G.mul G.id M.empty M.omega M.K s F := by
  obtain ⟨B,base⟩ := weight
  obtain ⟨D,h⟩ := M.relate M.K (M.power S)
    (push G.carrier (push G.mul (push G.id (push M.empty (push M.omega
      (push M.K (push s (M.env B))))))))
    (fun u => ∀ V, M.mem V (u 8) → M.mem (u 4) V → IU16411.Section M (u 9) (u 0) V →
      CoversProbe M (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) V (u 1))
    (by unfold IU16411.Section
        repeat first | apply dProbe | apply D.atom | apply D.atPair | apply D.iff |
          apply D.imp | apply D.every)
  change M.Rel M.K (M.power S) D (fun i R =>
    ∀ V, M.mem V s → M.mem G.id V → IU16411.Section M B i V →
      CoversProbe M G.carrier G.mul G.id M.empty M.omega M.K s V R) at h
  obtain ⟨F,m,l⟩ := ZFCModel.select h (fun i _ => by
    by_cases b : ∃ V, M.mem V s ∧ M.mem G.id V ∧ IU16411.Section M B i V
    · obtain ⟨V,hv,ev,bv⟩ := b
      obtain ⟨R,r,j⟩ := local_probe cp w ⟨B,base⟩ a hv ev
      refine ⟨_,r,?_⟩
      intro U _ _ k
      have u := M.laws.ext V U (fun x => (bv x).trans (k x).symm)
      exact u ▸ j
    exact ⟨S,(M.laws.power_spec _ _).mpr (fun _ e => e),
      fun V v e p => (b ⟨V,v,e,p⟩).elim⟩)
  refine ⟨F,m,?_⟩
  intro U hu eu
  obtain ⟨i,V,hi,hv,ev,sub,sec⟩ := base _ hu _ G.unit_mem eu
  obtain ⟨W,g,x,y,j,t⟩ := l _ hi _ hv ev sec
  refine ⟨_,_,hi,(m.2 _ hi).2,W,g,x,y,j,?_⟩
  intro n k z c hn mk v mc u
  have q := t _ _ _ _ hn mk v mc u
  exact ⟨q.1,fun r => sub _ (q.2 r)⟩

end IU1796.Lower
