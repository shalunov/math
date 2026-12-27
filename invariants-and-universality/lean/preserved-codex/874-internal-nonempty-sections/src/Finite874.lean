import Boundary874
open IU16410
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU874
variable {M : Sets.{u}}
open F

def Build (M : Sets.{u}) (A x B : M.obj) : Prop :=
  ∀ t, M.mem t B ↔ M.mem t A ∨ t = x

def KF (M : Sets.{u}) (I : M.obj) : Prop :=
  ∀ D, M.mem M.empty D →
    (∀ A x B, M.sub A I → M.mem A D → M.mem x I → ¬ M.mem x A →
      Build M A x B → M.mem B D) →
    ∀ B, M.sub B I → M.mem B D

namespace ZF
variable (z : ZF M) {I J A B f S X Y : M.obj}
include z

theorem empty_ext (h : ∀ x, ¬ M.mem x A) : A = M.empty :=
  z.ext _ _ fun x => ⟨fun g => False.elim (h x g), fun g => False.elim (z.empty_spec x g)⟩

theorem remove (A x : M.obj) : ∃ B, ∀ y, M.mem y B ↔ M.mem y A ∧ y ≠ x := by
  obtain ⟨B,h⟩ := z.separation (neg (.eq 0 1)) (fun _ => x) A
  simp only [negH,eqH,push] at h
  exact ⟨B,h⟩

theorem insert (A x : M.obj) : ∃ B, Build M A x B := by
  refine ⟨M.sUnion (M.pair A (M.singleton x)),fun t => ?_⟩
  rw [z.union_spec]
  constructor
  · rintro ⟨d,hd,ht⟩
    rcases (z.pair_spec _ _ _).mp hd with rfl|rfl
    · exact .inl ht
    · exact .inr (((z.pair_spec _ _ _).mp ht).elim id id)
  · rintro (h|rfl)
    · exact ⟨_,(z.pair_spec _ _ _).mpr (.inl rfl),h⟩
    · exact ⟨_,(z.pair_spec _ _ _).mpr (.inr rfl),(z.pair_spec _ _ _).mpr (.inl rfl)⟩

theorem kfinite (h : finite M I) : KF M I := by
  obtain ⟨n,hn,f,hf,fi,_⟩ := h
  intro D hd hs
  let r := fun k => ∀ A, M.sub A I → (∀ i, M.mem i A →
      ∃ j, M.atPair f i j ∧ M.mem j k) → M.mem A D
  have all : ∀ k, M.mem k M.omega → r k := by
    apply z.internal_induction (r := r)
    · let p := Formula.all (.imp (.mem 0 2)
        (.imp (.all (.imp (.mem 0 1) (ex (both (graphF 5 1 0) (.mem 0 3))))) (.mem 0 4)))
      obtain ⟨C,hc⟩ := z.separation p
        (push (M.power I) (push f (fun _ => D))) M.omega
      simp only [p,allH,impH,memH,exH,bothH,graphH z,push,z.power_spec] at hc
      exact ⟨C,hc⟩
    · intro A _ b
      have e : A = M.empty := by
        apply z.empty_ext
        intro i hi
        obtain ⟨j,_,hj⟩ := b _ hi
        exact z.empty_spec j hj
      rw [e]; exact hd
    · intro k _ ih A ha b
      rcases Classical.em (∃ i, M.mem i A ∧ M.app f i = k) with ⟨i,hi,ei⟩|none
      · obtain ⟨B,hb⟩ := z.remove A i
        have bi : M.sub B I := fun t ht => ha _ ((hb t).mp ht).1
        have bd : M.mem B D := by
          apply ih B bi
          intro t ht
          obtain ⟨ta,ne⟩ := (hb t).mp ht
          obtain ⟨j,g,hj⟩ := b t ta
          refine ⟨j,g,?_⟩
          rcases (z.succ_mem _ _).mp hj with q|rfl
          · exact q
          · exact False.elim (ne (fi _ _ (bi _ ht) (ha _ hi) ((z.app_eq hf g).trans ei.symm)))
        refine hs B i A bi bd (ha _ hi) (fun g => ((hb i).mp g).2 rfl) ?_
        intro t
        rw [hb]
        exact ⟨fun g => (Classical.em (t = i)).elim Or.inr (fun a => .inl ⟨g,a⟩),
          fun g => g.elim And.left (fun e => e.symm ▸ hi)⟩
      · apply ih A ha
        intro i hi
        obtain ⟨j,g,hj⟩ := b i hi
        refine ⟨j,g,?_⟩
        exact ((z.succ_mem _ _).mp hj).elim id
          (fun e => False.elim (none ⟨i,hi,(z.app_eq hf g).trans e⟩))
  exact fun B hb => all n hn B hb fun i hi =>
    ⟨_,(hf.2 i (hb i hi)).2,(hf.2 i (hb i hi)).1⟩

theorem k_induction {P : M.obj → Prop} (hi : KF M I)
    (hp : ∃ D, ∀ B, M.mem B D ↔ M.sub B I ∧ P B)
    (he : P M.empty)
    (hs : ∀ A x B, M.sub A I → P A → M.mem x I → ¬ M.mem x A → Build M A x B → P B)
    (hb : M.sub B I) : P B := by
  obtain ⟨D,hd⟩ := hp
  have e : M.mem M.empty D := (hd _).mpr ⟨fun x h => False.elim (z.empty_spec x h),he⟩
  apply And.right ((hd B).mp (hi D e ?_ B hb))
  intro A x E ha h hx n hE
  refine (hd E).mpr ⟨?_,hs A x E ha ((hd _).mp h).2 hx n hE⟩
  intro t ht
  exact ((hE t).mp ht).elim (ha t) (fun eq => eq.symm ▸ hx)

theorem map_from_graph {R : M.obj → M.obj → Prop}
    (graph : ∃ g, ∀ p, M.mem p g ↔ ∃ a b, M.mem a A ∧ R a b ∧ p = M.ordered a b)
    (total : ∀ a, M.mem a A → ∃ b, R a b)
    (typed : ∀ a b, M.mem a A → R a b → M.mem b B)
    (single : ∀ a b c, M.mem a A → R a b → R a c → b = c) :
    ∃ g, M.Map g A B ∧ ∀ a, M.mem a A → R a (M.app g a) := by
  obtain ⟨g,hg⟩ := graph
  have pair {a b} (q : M.atPair g a b) : M.mem a A ∧ R a b := by
    obtain ⟨x,y,hx,r,e⟩ := (hg _).mp q
    obtain ⟨rfl,rfl⟩ := z.orderedEq e
    exact ⟨hx,r⟩
  have value (a : M.obj) (ha : M.mem a A) : R a (M.app g a) := by
    obtain ⟨b,hb⟩ := total a ha
    rw [z.application g a b ((hg _).mpr ⟨a,b,ha,hb,rfl⟩)
      (fun c h => single a c b ha (pair h).2 hb)]
    exact hb
  refine ⟨g,⟨?_,fun a ha => ⟨typed _ _ ha (value a ha),
    (hg _).mpr ⟨a,_,ha,value a ha,rfl⟩⟩⟩,value⟩
  intro p hp
  obtain ⟨a,b,ha,hb,rfl⟩ := (hg _).mp hp
  exact ⟨a,ha,congrArg (M.ordered a) (single a b _ ha hb (value a ha))⟩

def mapF (f A B : Nat) : Formula :=
  both (.all (.imp (.mem 0 (f+1)) (ex (ex (both (.mem 1 (A+3))
    (both (.mem 0 (B+3)) (orderedF 2 1 0)))))))
    (.all (.imp (.mem 0 (A+1)) (ex (both (.mem 0 (B+2)) (both (graphF (f+2) 1 0)
      (.all (.imp (graphF (f+3) 2 0) (.eq 0 1))))))))
theorem mapH (v : Nat → M.obj) (i j k : Nat) :
    Formula.holds M.mem v (mapF i j k) ↔ M.Map (v i) (v j) (v k) := by
  simp only [mapF,bothH,allH,impH,memH,exH,orderedH z,graphH z,eqH,push]
  constructor
  · rintro ⟨sub,tot⟩
    constructor
    · intro t ht
      obtain ⟨x,y,hx,_,rfl⟩ := sub t ht
      obtain ⟨b,_,hb,hu⟩ := tot x hx
      exact ⟨x,hx,by rw [z.application _ _ _ hb hu,hu _ ht]⟩
    · intro x hx
      obtain ⟨y,hy,hp,hu⟩ := tot x hx
      rw [z.application _ _ _ hp hu]
      exact ⟨hy,hp⟩
  · intro h
    constructor
    · intro t ht
      obtain ⟨a,ha,rfl⟩ := h.1 t ht
      exact ⟨_,_,ha,(h.2 _ ha).1,rfl⟩
    · exact fun x hx => ⟨_,(h.2 _ hx).1,(h.2 _ hx).2,fun _ q => (z.app_eq h q).symm⟩
end ZF
end IU874
