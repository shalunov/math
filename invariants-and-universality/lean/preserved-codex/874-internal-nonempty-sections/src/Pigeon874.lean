import Finite874
open IU16410
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU874
variable {M : Sets.{u}}
open F

namespace ZF
variable (z : ZF M) {I A B X Y f : M.obj}
include z

theorem by_relation (A B : M.obj) (p : Formula) (s : Nat → M.obj)
    (R : M.obj → M.obj → Prop)
    (spec : ∀ a b t, M.mem a A → M.mem b B →
      (p.holds M.mem (push b (push a (push t s))) ↔ R a b))
    (total : ∀ a, M.mem a A → ∃ b, M.mem b B ∧ R a b)
    (single : ∀ a b c, M.mem a A → M.mem b B → M.mem c B → R a b → R a c → b = c) :
    ∃ g, M.Map g A B ∧ ∀ a, M.mem a A → R a (M.app g a) := by
  obtain ⟨T,ht⟩ := z.prod_exists A B
  let q := ex (ex (both (orderedF 2 1 0) p))
  obtain ⟨g,hg⟩ := z.separation q s T
  simp only [q,exH,bothH,orderedH z,push] at hg
  have gr : ∀ t, M.mem t g ↔
      ∃ a b, M.mem a A ∧ (M.mem b B ∧ R a b) ∧ t = M.ordered a b := by
    intro t
    rw [hg,ht]
    constructor
    · rintro ⟨⟨a,b,ha,hb,rfl⟩,c,d,e,h⟩
      obtain ⟨rfl,rfl⟩ := z.orderedEq e
      exact ⟨a,b,ha,⟨hb,(spec _ _ _ ha hb).mp h⟩,rfl⟩
    · rintro ⟨a,b,ha,⟨hb,h⟩,rfl⟩
      exact ⟨⟨a,b,ha,hb,rfl⟩,a,b,rfl,(spec _ _ _ ha hb).mpr h⟩
  obtain ⟨v,hv,h⟩ := z.map_from_graph (A := A) (B := B)
    (R := fun a b => M.mem b B ∧ R a b) ⟨g,gr⟩ total (fun _ _ _ t => t.1)
    (fun a b c ha t u => single _ _ _ ha t.1 u.1 t.2 u.2)
  exact ⟨v,hv,fun a ha => (h a ha).2⟩

theorem restrict {A B C D f : M.obj} (hf : M.Map f A B)
    (hc : M.sub C A) (hd : ∀ i, M.mem i C → M.mem (M.app f i) D) :
    ∃ g, M.Map g C D ∧ ∀ i, M.mem i C → M.app g i = M.app f i := by
  apply z.by_relation C D (graphF 3 1 0) (fun _ => f) (fun a b => b = M.app f a)
  · intro i j t hi _
    rw [graphH z]
    exact (z.graph_iff hf (hc _ hi)).trans eq_comm
  · exact fun i h => ⟨_,hd _ h,rfl⟩
  · exact fun _ _ _ _ _ _ r t => r.trans t.symm

theorem compose {A B C f g : M.obj} (hf : M.Map f A B) (hg : M.Map g B C) :
    ∃ v, M.Map v A C ∧ ∀ i, M.mem i A → M.app v i = M.app g (M.app f i) := by
  apply z.by_relation A C (ex (both (graphF 4 2 0) (graphF 5 0 1)))
    (push f (fun _ => g)) (fun i j => j = M.app g (M.app f i))
  · intro i j t hi _
    simp only [exH,bothH,graphH z,push]
    constructor
    · rintro ⟨x,hx,q⟩
      rw [z.app_eq hf hx,z.app_eq hg q]
    · rintro rfl
      exact ⟨_,(hf.2 _ hi).2,(hg.2 _ (hf.2 _ hi).1).2⟩
  · exact fun i h => ⟨_,(hg.2 _ (hf.2 _ h).1).1,rfl⟩
  · exact fun _ _ _ _ _ _ r t => r.trans t.symm

def injF (f : Nat) : Formula :=
  .all (.all (.all (.imp (graphF (f+3) 2 0) (.imp (graphF (f+3) 1 0) (.eq 2 1)))))
def ontoF (f A B : Nat) : Formula :=
  .all (.imp (.mem 0 (B+1)) (ex (both (.mem 0 (A+2)) (graphF (f+2) 0 1))))

theorem injH (v : Nat → M.obj) (i : Nat) (hf : M.Map (v i) A B) :
    Formula.holds M.mem v (injF i) ↔ M.InjOn (v i) A := by
  simp only [injF,allH,impH,graphH z,eqH,push]
  constructor
  · intro h a b ha hb e
    exact h _ _ _ (hf.2 _ ha).2 ((z.graph_iff hf hb).mpr e.symm)
  · intro h a b c ha hb
    obtain ⟨x,hx,ex⟩ := hf.1 _ ha
    obtain ⟨y,hy,ey⟩ := hf.1 _ hb
    have ax := (z.orderedEq ex).1
    have by' := (z.orderedEq ey).1
    exact h _ _ (ax.symm ▸ hx) (by'.symm ▸ hy) ((z.app_eq hf ha).trans (z.app_eq hf hb).symm)

theorem ontoH (v : Nat → M.obj) (i j k : Nat) (hf : M.Map (v i) (v j) (v k)) :
    Formula.holds M.mem v (ontoF i j k) ↔ M.Onto (v i) (v j) (v k) := by
  simp only [ontoF,allH,impH,graphH z,memH,exH,bothH,push]
  exact forall_congr' fun _ => forall_congr' fun _ => exists_congr fun _ =>
    and_congr_right fun hx => z.graph_iff hf hx

def Ded (M : Sets.{u}) (A : M.obj) : Prop :=
  ∀ f, M.Map f A A → M.InjOn f A → M.Onto f A A

theorem ded_step {x : M.obj} (ha : Ded M A) (nx : ¬ M.mem x A) (hb : Build M A x B) :
    Ded M B := by
  intro g hg gi
  have ab : M.sub A B := fun i hi => (hb i).mpr (.inl hi)
  have xb := (hb x).mpr (.inr rfl)
  let c := M.app g x
  let r := fun i j => M.atPair g i j ∨ (M.atPair g i x ∧ j = c)
  have nox {a : M.obj} (h : M.mem a A) : a ≠ x := fun e => nx (e ▸ h)
  have nxg {a : M.obj} (h : M.mem a A) : M.app g a ≠ c :=
    fun e => nox h (gi a x (ab _ h) xb e)
  have eqr {i j : M.obj} (hj : M.mem j A) (hr : r i j) :
      (M.app g i = j ∧ M.app g i ≠ x) ∨ (M.app g i = x ∧ j = c) := by
    rcases hr with h|⟨h,e⟩
    · have w := z.app_eq hg h
      exact .inl ⟨w,fun q => nox hj (w.symm.trans q)⟩
    · exact .inr ⟨z.app_eq hg h,e⟩
  have build : ∃ f, M.Map f A A ∧ ∀ i, M.mem i A → r i (M.app f i) := by
    apply z.by_relation A A (either (graphF 3 1 0) (both (graphF 3 1 4) (.eq 0 5)))
      (push g (push x (fun _ => c))) r
    · intro i j t _ _
      simp only [eitherH,bothH,graphH z,eqH,push]
      rfl
    · intro i hi
      obtain ⟨w,q⟩ := hg.2 _ (ab _ hi)
      rcases (hb _).mp w with h|h
      · exact ⟨_,h,.inl q⟩
      · have ca : M.mem c A := ((hb c).mp (hg.2 _ xb).1).elim id
          (fun e => False.elim (nxg hi (h.trans e.symm)))
        exact ⟨c,ca,.inr ⟨(z.graph_iff hg (ab _ hi)).mpr h,rfl⟩⟩
    · intro i j k _ hj hk rj rk
      rcases eqr hj rj with ⟨a,b⟩|⟨a,b⟩ <;> rcases eqr hk rk with ⟨h,q⟩|⟨h,q⟩
      · exact a.symm.trans h
      · exact False.elim (b h)
      · exact False.elim (q a)
      · exact b.trans q.symm
  obtain ⟨f,hf,q⟩ := build
  have fi : M.InjOn f A := by
    intro i j hi hj e
    apply gi _ _ (ab _ hi) (ab _ hj)
    rcases eqr (hf.2 _ hi).1 (q _ hi) with ⟨a,_⟩|⟨a,b⟩ <;>
      rcases eqr (hf.2 _ hj).1 (q _ hj) with ⟨h,_⟩|⟨h,t⟩
    · exact a.trans (e.trans h.symm)
    · exact False.elim (nxg hi (a.trans (e.trans t)))
    · exact False.elim (nxg hj (h.trans (e.symm.trans b)))
    · exact a.trans h.symm
  have fo := ha f hf fi
  intro y hy
  rcases (hb y).mp hy with ya|rfl
  · obtain ⟨i,hi,ei⟩ := fo y ya
    rcases eqr (hf.2 _ hi).1 (q _ hi) with ⟨e,_⟩|⟨_,e⟩
    · exact ⟨i,ab _ hi,e.trans ei⟩
    · exact ⟨x,xb,e.symm.trans ei⟩
  · rcases (hb c).mp (hg.2 _ xb).1 with ca|e
    · obtain ⟨i,hi,ei⟩ := fo c ca
      rcases eqr (hf.2 _ hi).1 (q _ hi) with ⟨e,_⟩|⟨e,_⟩
      · exact False.elim (nxg hi (e.trans ei))
      · exact ⟨i,ab _ hi,e⟩
    · exact ⟨_,xb,e⟩

theorem pigeonhole (hi : KF M I) (ha : M.sub A I) : Ded M A := by
  refine z.k_induction (P := Ded M) hi ?_ ?_ (fun _ _ _ _ h _ n b => z.ded_step h n b) ha
  · let p := Formula.all (.imp (mapF 0 1 1) (.imp (injF 0) (ontoF 0 1 1)))
    obtain ⟨D,h⟩ := z.separation p (fun _ => M.empty) (M.power I)
    refine ⟨D,fun a => ?_⟩
    rw [h,z.power_spec]
    apply and_congr_right
    intro _
    unfold p
    rw [allH]
    apply forall_congr'
    intro f
    rw [impH,z.mapH]
    apply forall_congr'
    intro hf
    rw [impH,z.injH _ _ hf,z.ontoH _ _ _ _ hf]
    rfl
  · exact fun _ _ _ t ht => False.elim (z.empty_spec t ht)
end ZF
#print axioms ZF.pigeonhole
end IU874
