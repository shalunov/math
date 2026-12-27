import Cylinders874
open IU16410
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU874
variable {M : Sets.{u}}

open F
def Recursive (M : Sets.{u}) (R : M.obj) : Prop :=
  M.atPair R M.empty M.empty ∧ ∀ x y, M.atPair R x y →
    M.atPair R (M.succ x) (M.succ (M.succ y))
namespace ZF
variable (z : ZF M) {x y S X R T : M.obj}
include z

theorem asymm (h : M.mem x y) : ¬ M.mem y x := by
  intro h'
  have hne : M.pair x y ≠ M.empty := by
    intro e
    have a := (z.pair_spec x y x).mpr (.inl rfl)
    rw [e] at a
    exact z.empty_spec x a
  obtain ⟨a,ha,hb⟩ := z.foundation _ hne
  rcases (z.pair_spec _ _ _).mp ha with rfl|rfl
  · exact hb y h' ((z.pair_spec _ _ _).mpr (.inr rfl))
  · exact hb x h ((z.pair_spec _ _ _).mpr (.inl rfl))

theorem succ_inj (h : M.succ x = M.succ y) : x = y := by
  have a := (z.succ_mem x x).mpr (.inr rfl)
  have b := (z.succ_mem y y).mpr (.inr rfl)
  rw [h] at a
  rw [← h] at b
  rcases (z.succ_mem _ _).mp a with f|f
  · exact ((z.succ_mem _ _).mp b).elim (fun g => False.elim (z.asymm f g)) Eq.symm
  · exact f

theorem succ_ne (x : M.obj) : M.succ x ≠ M.empty := by
  intro h
  have f := (z.succ_mem x x).mpr (.inr rfl)
  rw [h] at f
  exact z.empty_spec _ f

def sucF (x y : Nat) : Formula :=
  .all (iffF (.mem 0 (y+1)) (either (.mem 0 (x+1)) (.eq 0 (x+1))))
theorem sucH (v : Nat → M.obj) (i j : Nat) :
    Formula.holds M.mem v (sucF i j) ↔ v j = M.succ (v i) := by
  simp only [sucF,allH,iffH,eitherH,memH,eqH,push]
  constructor
  · exact fun h => z.ext _ _ fun t => (h t).trans (z.succ_mem _ _).symm
  · intro h t; rw [h,z.succ_mem]

def recF (r o : Nat) : Formula :=
  both (graphF r o o) (.all (.all (.imp (graphF (r+2) 1 0)
    (ex (ex (ex (both (sucF 4 2) (both (sucF 3 1)
      (both (sucF 1 0) (graphF (r+5) 2 0))))))))))
theorem recH (v : Nat → M.obj) (r o : Nat) (h : v o = M.empty) :
    Formula.holds M.mem v (recF r o) ↔ Recursive M (v r) := by
  simp only [recF,bothH,allH,impH,exH,graphH z,sucH z,push,h]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,fun t u g => ?_⟩
    obtain ⟨_,_,_,rfl,rfl,rfl,q⟩ := b t u g
    exact q
  · exact fun ⟨a,b⟩ => ⟨a,fun t u g => ⟨_,_,_,rfl,rfl,rfl,b t u g⟩⟩

theorem rec_minimal :
    ∃ T R, product M M.omega M.omega T ∧ M.sub R T ∧ Recursive M R ∧
      ∀ U, Recursive M U → M.sub R U := by
  obtain ⟨T,ht⟩ := z.prod_exists M.omega M.omega
  let p := Formula.all (.imp (recF 0 2) (.mem 1 0))
  obtain ⟨R,h⟩ := z.separation p (fun _ => M.empty) T
  have e (a : M.obj) : M.mem a R ↔ M.mem a T ∧ ∀ U, Recursive M U → M.mem a U := by
    rw [h]
    apply and_congr_right
    intro _
    unfold p
    rw [allH]
    apply forall_congr'
    intro U
    rw [impH,z.recH _ _ _ rfl,memH]
    rfl
  have hsub : M.sub R T := fun a ha => ((e a).mp ha).1
  refine ⟨T,R,ht,hsub,⟨?_,?_⟩,fun U hu a ha => ((e a).mp ha).2 U hu⟩
  · exact (e _).mpr ⟨(ht _).mpr ⟨_,_,z.infinity.1.1,z.infinity.1.1,rfl⟩,fun _ hu => hu.1⟩
  · intro a b hq
    obtain ⟨x,y,hx,hy,hxy⟩ := (ht _).mp (hsub _ hq)
    obtain ⟨rfl,rfl⟩ := z.orderedEq hxy
    exact (e _).mpr ⟨(ht _).mpr ⟨_,_,z.infinity.1.2 _ hx,
      z.infinity.1.2 _ (z.infinity.1.2 _ hy),rfl⟩,fun U hu =>
      hu.2 _ _ (((e _).mp hq).2 U hu)⟩

theorem rec_inv (hr : Recursive M R) (hm : ∀ U, Recursive M U → M.sub R U)
    (h : M.atPair R x y) : (x = M.empty ∧ y = M.empty) ∨
    ∃ a b, M.atPair R a b ∧ M.succ a = x ∧ M.succ (M.succ b) = y := by
  apply Classical.byContradiction
  intro n
  obtain ⟨U,hu⟩ := z.complement R (M.singleton (M.ordered x y))
  have drop (a b : M.obj) (hb : M.atPair R a b)
      (e : ¬ (a = x ∧ b = y)) : M.atPair U a b :=
    (hu _).mpr ⟨hb,fun t => e (z.orderedEq (((z.pair_spec _ _ _).mp t).elim id id))⟩
  have q : Recursive M U := by
    refine ⟨drop _ _ hr.1 (fun ⟨a,b⟩ => n (.inl ⟨a.symm,b.symm⟩)),?_⟩
    intro a b g
    have hg := ((hu _).mp g).1
    exact drop _ _ (hr.2 a b hg) (fun t => n (.inr ⟨a,b,hg,t⟩))
  exact ((hu _).mp (hm U q _ h)).2 ((z.pair_spec _ _ _).mpr (.inl rfl))

theorem doubling_exists : ∃ d, doubling M d := by
  obtain ⟨T,R,ht,hsub,hr,hm⟩ := z.rec_minimal
  have total : ∀ x, M.mem x M.omega → ∃ y, M.atPair R x y ∧
      ∀ u, M.atPair R x u → u = y := by
    apply z.internal_induction (r := fun x => ∃ y, M.atPair R x y ∧
      ∀ u, M.atPair R x u → u = y)
    · let p := ex (both (graphF 2 1 0) (.all (.imp (graphF 3 2 0) (.eq 0 1))))
      obtain ⟨A,h⟩ := z.separation p (fun _ => R) M.omega
      simp only [p,exH,bothH,allH,impH,graphH z,eqH,push] at h
      exact ⟨A,h⟩
    · refine ⟨M.empty,hr.1,fun u h => ?_⟩
      rcases z.rec_inv hr hm h with a|⟨b,_,_,e,_⟩
      · exact a.2
      · exact False.elim (z.succ_ne b e)
    · rintro x _ ⟨y,hxy,hy⟩
      refine ⟨_,hr.2 x y hxy,fun t g => ?_⟩
      rcases z.rec_inv hr hm g with e|⟨a,b,hb,ha,rfl⟩
      · exact False.elim (z.succ_ne x e.1)
      · have := z.succ_inj ha; subst a
        rw [hy _ hb]
  have graph (x : M.obj) (hx : M.mem x M.omega) :
      M.atPair R x (M.app R x) ∧ ∀ y, M.atPair R x y → M.app R x = y := by
    obtain ⟨y,hy,h⟩ := total x hx
    rw [z.application _ _ _ hy h]
    exact ⟨hy,fun u f => (h u f).symm⟩
  have left : M.Map R M.omega M.omega := by
    constructor
    · intro t h
      obtain ⟨a,b,ha,_,rfl⟩ := (ht _).mp (hsub t h)
      exact ⟨a,ha,by rw [(graph a ha).2 _ h]⟩
    · intro x hx
      have h := (graph _ hx).1
      obtain ⟨a,b,_,hb,e⟩ := (ht _).mp (hsub _ h)
      rw [← (z.orderedEq e).2] at hb
      exact ⟨hb,h⟩
  exact ⟨R,left,(graph _ z.infinity.1.1).2 _ hr.1,
    fun x hx => (graph _ (z.infinity.1.2 x hx)).2 _ (hr.2 _ _ (graph _ hx).1)⟩

theorem inputs_exist :
    ∃ C d, maps M M.omega M.two C ∧ doubling M d := by
  obtain ⟨C,hc⟩ := z.maps_exists M.omega M.two
  obtain ⟨d,hd⟩ := z.doubling_exists
  exact ⟨C,d,hc,hd⟩
end ZF
#print axioms ZF.inputs_exist
end IU874
