import IU632FactorialNat
import IU632FactorialTuple

/-! The internal graph enumerating the ordered injections. The argument
uses induction on the model's k and allows nonstandard lengths. -/
open IU16410 IU823FO
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

namespace Factorial

def Count (n k : N M) := ∃ X, (∀ u, M.mem u X ↔ InjTuple M k n.v u) ∧
  Equinumerous M (ways n k).v X

theorem zero (n : N M) : Count n 0 := by
  obtain ⟨Y,hY⟩ := inj_set M 0 n.v
  have t : InjTuple M 0 n.v M.empty :=
    ⟨⟨fun z h => (M.empty_spec z h).elim,fun i hi => (M.empty_spec i hi).elim⟩,
      fun i _ hi => (M.empty_spec i hi).elim⟩
  refine ⟨Y,hY,?_⟩
  rw [ways_zero]
  obtain ⟨f,hf,p⟩ := graph_exists_on (1 : N M).v (B:=fun x => M.mem x Y) (V.const M.empty)
    (fun _ _ => (hY _).mpr t)
  have one (i) (hi : M.mem i (1 : N M).v) : i = M.empty :=
    ((mem_succ M M.empty _).mp hi).resolve_left (M.empty_spec _)
  refine ⟨f,hf,?_⟩
  intro y hy
  have e : y = M.empty := tuple_eq ((hY y).mp hy) t (fun i hi => (M.empty_spec i hi).elim)
  rw [e]
  exact ⟨M.empty,⟨next (0 : N M),p _ (next (0 : N M))⟩,fun i h => one i h.1⟩

/-- For index (n+1)*b+i the new last entry is i. Its prefix is the
b-th shorter injection with the two values i and n exchanged. -/
def Enumerates (n k a : N M) (f Y z v : M.obj) :=
  M.mem v Y ∧ ∃ i b : N M, i < S n ∧ b < a ∧ z = (plus (mulN (S n) b) i).v ∧
    Link n k i.v (read M f b.v) v

theorem step {n k : N M} (h : Count n k) : Count (S n) (S k) := by
  obtain ⟨X,hX,f,hf,surj⟩ := h
  obtain ⟨Y,hY⟩ := inj_set M (S k) (S n).v
  refine ⟨Y,hY,?_⟩
  rw [ways_ss]
  let a := ways n k
  let B := mulN (S n) a
  let rel := Enumerates n k a f Y
  let F := fun z => pick M.empty (rel z)
  have d : V (base M) F := by
    apply V.pick (r:=rel) (V.const _)
    unfold rel Enumerates Link
    repeat' first | with_reducible apply v_swap | with_reducible apply num_mulN | fo2
  have old : Slot M a X f := hf
  have short (b : N M) (hb : b < a) : InjTuple M k n.v (read M f b.v) :=
    (hX _).mp (old.entry hb).1
  have formula (z) (hz : M.mem z B.v) (v) : rel z v ↔ F z = v := by
    let x : N M := ⟨z,nat_sub_omega B _ hz⟩
    obtain ⟨i,b,hi,hb,e⟩ := split_mul (x:=x) (a:=S n) (b:=a) hz
    obtain ⟨u,hu,link⟩ := forward (j:=i.v) hi (short _ hb)
    have zv : z = (plus (mulN (S n) b) i).v := congrArg N.v e
    have ok : rel z u := ⟨(hY _).mpr hu,i,b,hi,hb,zv,link⟩
    have uniq (w) (r : rel z w) : w = u := by
      obtain ⟨hw,p,q,hp,_,eq,l⟩ := r
      obtain ⟨rfl,rfl⟩ := unique hp hi (N.ext (eq.symm.trans zv))
      exact same_extension ((hY _).mp hw) hu l link
    have ef : F z = u := pick_spec ok uniq
    rw [ef]
    exact ⟨fun r => (uniq _ r).symm, fun q => q ▸ ok⟩
  obtain ⟨g,hg,ap⟩ := graph_exists_on B.v (B:=fun v => M.mem v Y) d
    (fun z hz => ((formula z hz _).mpr rfl).1)
  refine ⟨g,hg,?_⟩
  intro v hv
  obtain ⟨hi,u,hu,link⟩ := backward ((hY v).mp hv)
  let i : N M := ⟨read M v k.v,nat_sub_omega _ _ hi⟩
  obtain ⟨z,⟨hz,p⟩,uq⟩ := surj u ((hX _).mpr hu)
  let b : N M := ⟨z,nat_sub_omega a _ hz⟩
  have ev : read M f b.v = u := read_spec hf p
  have index : plus (mulN (S n) b) i < B := inside (i:=i) (a:=S n) (j:=b) hi hz
  have val : F (plus (mulN (S n) b) i).v = v := by
    apply (formula _ index _).mp
    refine ⟨hv,i,b,hi,hz,rfl,?_⟩
    rwa [ev]
  refine ⟨_,⟨index,by rw [← val]; exact ap _ index⟩,?_⟩
  rintro y ⟨hy,py⟩
  obtain ⟨_,j,c,_,hc,rfl,r⟩ := (formula y hy v).mpr
    ((read_spec hg (ap y hy)).symm.trans (read_spec hg py))
  have eq : j = i := N.ext r.1.symm
  subst j
  have tu := same_prefix (short _ hc) hu r link
  have cb : c = b := N.ext (uq c.v ⟨hc, by
    rw [← tu]; exact (app_iff _ _ _ _).mpr (old.entry hc).2⟩)
  rw [cb]

end Factorial

theorem placement_count (n k : N M) (h : k ≤ n) :
    ∃ X, (∀ u, M.mem u X ↔ InjTuple M k n.v u) ∧ Equinumerous M (ways n k).v X := by
  apply D.ind (r:=fun j => ∀ m, j ≤ m → Factorial.Count m j) _ _ _ k n h
  · unfold Factorial.Count InjTuple Equinumerous graph ExistsUnique
    simp only [app_iff,op_iff]
    repeat' first | with_reducible apply num_ways | fo2
  · exact fun m _ => Factorial.zero m
  intro j ih m hm
  rcases casesN m with rfl|⟨l,rfl⟩
  · exact (lt0 _ (Sle.mp hm)).elim
  exact Factorial.step (ih _ (ltS.mp (Sle.mp hm)))

end InvariantsUniversality.Chapter6.InternalJ
