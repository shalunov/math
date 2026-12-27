import IU11121PlaneLaw
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

def PartialGraph (V : ZFCModel.{0}) (k i x y s r : V.obj) :=
  V.Map x k i ∧ V.InjOn x k ∧ V.Map y k i ∧ V.InjOn y k ∧
  V.sub s i ∧ (∀ a, V.mem a s ↔ ∃ n, V.mem n k ∧ V.app x n = a) ∧
  V.Map r s i ∧ V.InjOn r s ∧ ∀ n, V.mem n k → V.app r (V.app x n) = V.app y n

theorem pair_graph (mx : V.Map x k i) (ix : V.InjOn x k)
    (my : V.Map y k i) (iy : V.InjOn y k) : ∃ s r, PartialGraph V k i x y s r := by
  obtain ⟨s,hs⟩ := V.cut i (push k (V.env x))
    (fun z => ∃ n, V.mem n (z 1) ∧ V.atPair (z 2) n (z 0)) (by sets16410)
  have image (a) : V.mem a s ↔ ∃ n, V.mem n k ∧ V.app x n = a := by
    rw [hs]
    constructor
    · rintro ⟨_,n,hn,e⟩
      exact ⟨n,hn,map_at mx e⟩
    rintro ⟨n,hn,rfl⟩
    exact ⟨(mx.2 n hn).1,n,hn,(mx.2 n hn).2⟩
  obtain ⟨A,hA⟩ := V.relate s i (push x (V.env y))
    (fun z => ∃ n, V.atPair (z 2) n (z 0) ∧ V.atPair (z 3) n (z 1)) (by sets16410)
  obtain ⟨r,mr,ev⟩ := select hA (by
    intro a ha
    obtain ⟨n,hn,rfl⟩ := (image a).mp ha
    exact ⟨_,(my.2 n hn).1,n,(mx.2 n hn).2,(my.2 n hn).2⟩)
  have formula (n) (hn : V.mem n k) : V.app r (V.app x n) = V.app y n := by
    obtain ⟨m,hx,hy⟩ := ev _ ((image _).mpr ⟨n,hn,rfl⟩)
    have eq := ix _ _ (pair_domain mx hx).1 hn (map_at mx hx)
    exact (map_at my hy).symm.trans (congrArg (V.app y) eq)
  refine ⟨s,r,mx,ix,my,iy,fun a h => ((hs a).mp h).1,image,mr,?_,formula⟩
  intro a d ha hd eq
  obtain ⟨n,hn,rfl⟩ := (image _).mp ha
  obtain ⟨m,hm,rfl⟩ := (image _).mp hd
  rw [formula _ hn,formula _ hm] at eq
  exact congrArg (V.app x) (iy _ _ hn hm eq)

end
end IU11121.ProductSpace
