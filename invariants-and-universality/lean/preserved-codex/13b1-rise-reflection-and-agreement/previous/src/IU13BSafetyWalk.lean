import IU13BSafetyDichotomy

namespace IU13B.ModelBT.Wadge.Safety
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1600000

/-! Deterministic play inside the safe part. All the recursion and
all the data, including the entire omega-sequence, belong to M. -/
def Update (M : ZFCModel.{0}) (f g x i p q : M.obj) :=
  (M.mem i x ∧ M.atPair g p q) ∨ (¬M.mem i x ∧ M.atPair f p q)

def Walk (M : ZFCModel.{0}) (o z Y p f g x b : M.obj) :=
  M.Map b o Y ∧ M.atPair b z p ∧ ∀ i, M.mem i o →
    ∃ j a d, j = M.succ i ∧ M.atPair b i a ∧ M.atPair b j d ∧ Update M f g x i a d

theorem dWalk (M : ZFCModel.{0}) (o z Y p f g x b : Nat) :
    M.D (fun s => Walk M (s o) (s z) (s Y) (s p) (s f) (s g) (s x) (s b)) := by
  unfold Walk Update
  sets16410

theorem update_total (mf : M.Map f Y Y) (mg : M.Map g Y Y) (hp : M.mem p Y) (x i : M.obj) :
    ∃ q, M.mem q Y ∧ Update M f g x i p q := by
  by_cases h : M.mem i x
  · exact ⟨_,(mg.2 _ hp).1,.inl ⟨h,(mg.2 _ hp).2⟩⟩
  exact ⟨_,(mf.2 _ hp).1,.inr ⟨h,(mf.2 _ hp).2⟩⟩

def Next (M : ZFCModel.{0}) (f g x u v : M.obj) :=
  ∃ i a j d, u = M.ordered i a ∧ v = M.ordered j d ∧ j = M.succ i ∧ Update M f g x i a d

def Entry (M : ZFCModel.{0}) (H i a : M.obj) := ∃ u, M.atPair H i u ∧ u = M.ordered i a

theorem step (m : M.Map H M.omega X) (n : ∀ i, M.mem i M.omega →
    Next M f g x (M.app H i) (M.app H (M.succ i))) (e : Entry M H i a) :
    ∃ d, Entry M H (M.succ i) d ∧ Update M f g x i a d := by
  obtain ⟨_,b,rfl⟩ := e
  have hi := (pair_domain m b).1
  obtain ⟨j,w,k,d,r,t,u,h⟩ := n _ hi
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((map_at m b).symm.trans r)
  subst k
  exact ⟨d,⟨_,(m.2 _ (M.laws.infinity.1.2 _ hi)).2,t⟩,h⟩

theorem walk (mf : M.Map f Y Y) (mg : M.Map g Y Y) (hp : M.mem p Y) (x : M.obj) :
    ∃ b, Walk M M.omega M.empty Y p f g x b := by
  obtain ⟨X,t⟩ := M.cartesian M.omega Y
  obtain ⟨R,u⟩ := M.relate X X (push f (push g (M.env x)))
    (fun s => Next M (s 2) (s 3) (s 4) (s 0) (s 1)) (by unfold Next Update; sets16410)
  change M.Rel X X R (Next M f g x) at u
  obtain ⟨l,m,b⟩ := select u (fun a ha => by
    obtain ⟨i,c,hi,hc,rfl⟩ := (t _).mp ha
    obtain ⟨q,hq,d⟩ := update_total mf mg hc x i
    exact ⟨_,(t _).mpr ⟨_,q,M.laws.infinity.1.2 _ hi,hq,rfl⟩,i,c,_,q,rfl,rfl,rfl,d⟩)
  have z := M.laws.infinity.1.1
  obtain ⟨H,v,e⟩ := M.iterate m ((t _).mpr ⟨_,_,z,hp,rfl⟩)
  have n (i) (hi : M.mem i M.omega) : Next M f g x (M.app H i) (M.app H (M.succ i)) := by
    rw [M.run_eval m v e _ hi]
    exact b _ (v.2 _ hi).1
  have init : Entry M H M.empty p := ⟨_,e.1,rfl⟩
  have total : ∀ i, M.mem i M.omega → ∃ a, Entry M H i a := by
    refine M.induct (M.env H) (fun s => ∃ a, Entry M (s 1) (s 0) a)
      (by unfold Entry; int16410) ⟨_,init⟩ ?_
    rintro i _ ⟨a,r⟩
    obtain ⟨c,d,_⟩ := step v n (show Entry M H i a from r)
    exact ⟨c,d⟩
  have uniq {i a d} (r : Entry M H i a) (s : Entry M H i d) : a = d := by
    obtain ⟨_,w,rfl⟩ := r
    obtain ⟨_,q,rfl⟩ := s
    exact (ordered_inj (M := M) ((map_at v w).symm.trans (map_at v q))).2
  obtain ⟨B,k⟩ := M.relate M.omega Y (M.env H)
    (fun s => Entry M (s 2) (s 0) (s 1)) (by unfold Entry; int16410)
  change M.Rel M.omega Y B (Entry M H) at k
  obtain ⟨b',mb,s⟩ := select k (fun i hi => by
    obtain ⟨a,w⟩ := total i hi
    refine ⟨a,?_,w⟩
    obtain ⟨_,q,rfl⟩ := w
    obtain ⟨_,_,_,h,r⟩ := (t _).mp (pair_domain v q).2
    exact (ordered_inj (M := M) r).2.symm ▸ h)
  refine ⟨b',mb,uniq (s _ z) init ▸ (mb.2 _ z).2,?_⟩
  intro i hi
  obtain ⟨q,w,h⟩ := step v n (s _ hi)
  have j := M.laws.infinity.1.2 _ hi
  exact ⟨_,_,_,rfl,(mb.2 _ hi).2,(mb.2 _ j).2,uniq w (s _ j) ▸ h⟩

end IU13B.ModelBT.Wadge.Safety
