import Iteration824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {p a i b X Y : M.obj} {f : Formula}
include h
theorem scale_set (p : M.obj) (f : Formula) (o : M.Ordinal a) :
    ∃ B, M.mem a B ∧ (∀ b, M.mem b B → M.Ordinal b) ∧
      ∀ b, M.mem b B → ∃ c, M.mem c B ∧ scale M p f b c := by
  let v := push M.omega (push M.empty (push p fun _ => a))
  have k := fun i x => reaches_ok h f (push x (push i v)) 2 3 4 5 1 0 rfl rfl
  obtain ⟨B,e⟩ := h.replacement (reachesF f 2 3 4 5 1 0) v M.omega (by
    intro i ni
    obtain ⟨x,t,_,g⟩ := iteration h p f o i ni
    exact ⟨x,(k i x).mpr t,fun y v => g y ((k _ _).mp v)⟩)
  have d : ∀ b, M.mem b B ↔ ∃ i, nat M i ∧ reaches M p f a i b :=
    fun b => (e b).trans (exists_congr fun i => and_congr Iff.rfl (k _ _))
  have r : ∀ b, M.mem b B → M.Ordinal b := by
    intro b t
    obtain ⟨i,ni,m⟩ := (d b).mp t
    obtain ⟨x,_,g,l⟩ := iteration h p f o i ni
    rw [l b m]
    exact g
  refine ⟨B,(d _).mpr ⟨_,h.zero_nat,(start h).mpr rfl⟩,r,?_⟩
  intro b t
  obtain ⟨c,y⟩ := scale_total h p f (r b t)
  obtain ⟨i,ni,m⟩ := (d b).mp t
  exact ⟨c,(d _).mpr ⟨_,h.succ_nat ni,(advance h ni).mpr ⟨_,m,y⟩⟩,y.2.1⟩

omit h in
theorem wider (e : env M X i) (m : M.sub X Y) : env M Y i := by
  obtain ⟨n,u,g⟩ := e
  exact ⟨n,u,g.1,fun j t => ⟨m _ (g.2 _ t).1,(g.2 _ t).2⟩⟩

def adequate (M : Sets.{u}) (p X : M.obj) (f : Formula) :=
  ∀ v : Nat → M.obj, (∀ i, M.mem (v i) X) → ∀ n : Nat,
    ∃ s, env M X s ∧ fits M s v n ∧ enough M p X s f

theorem adequate_exists (p : M.obj) (f : Formula) (o : M.Ordinal a) :
    ∃ b Y, M.Ordinal b ∧ M.mem a b ∧ level M p b Y ∧ adequate M p Y f := by
  obtain ⟨B,t,g,k⟩ := scale_set h p f o
  let b := M.sUnion B
  have ob := sup_ord h g
  have cofinal : ∀ c, M.mem c B → M.mem c b := by
    intro c m
    obtain ⟨d,u,z⟩ := k _ m
    exact (h.union_spec ..).mpr ⟨_,u,z.1⟩
  obtain ⟨Y,y⟩ := level_exists h p _ ob
  refine ⟨b,Y,ob,cofinal _ t,y,?_⟩
  intro v e n
  have each : ∀ i, ∃ c X, M.mem c B ∧ level M p c X ∧ M.mem (v i) X := by
    intro i
    obtain ⟨j,Z,m,u,l⟩ := (stage_unfold h ob y _).mp (e i)
    obtain ⟨c,hc,r⟩ := (h.union_spec ..).mp m
    obtain ⟨X,x⟩ := level_exists h p c (g _ hc)
    exact ⟨_,_,hc,x,(stage_unfold h (g _ hc) x _).mpr ⟨_,_,r,u,l⟩⟩
  have all : ∀ n : Nat, ∃ c X, M.mem c B ∧ level M p c X ∧
      ∀ i, i < n → M.mem (v i) X := by
    intro n
    induction n with
    | zero =>
      obtain ⟨X,x⟩ := level_exists h p _ o
      exact ⟨_,_,t,x,fun _ m => False.elim (Nat.not_lt_zero _ m)⟩
    | succ n ih =>
      obtain ⟨c,X,hc,x,u⟩ := ih
      obtain ⟨d,Z,hd,z,m⟩ := each n
      have case1 : M.mem (v n) X → ∀ i, i < n+1 → M.mem (v i) X := by
        intro r i l
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with a|rfl
        · exact u _ a
        · exact r
      rcases h.compare (g c hc) (g d hd) with rfl|q|q
      · obtain rfl := level_unique h p _ (g _ hc) _ _ x z
        exact ⟨_,_,hc,x,case1 m⟩
      · refine ⟨_,_,hd,z,?_⟩
        intro i l
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with a|rfl
        · exact monotone h (g _ hc) (g _ hd) ((g _ hd).1 _ q) x z _ (u i a)
        · exact m
      · exact ⟨_,_,hc,x,case1 (monotone h (g _ hd) (g _ hc) ((g _ hc).1 _ q) z x _ m)⟩
  obtain ⟨c,X,m,x,l⟩ := all n
  obtain ⟨s,u,r⟩ := env_prefix h X v n l
  obtain ⟨d,w,_,X',Z,x',z,q⟩ := k c m
  obtain rfl := level_unique h p c (g c m) _ _ x x'
  exact ⟨s,wider u (monotone h (g c m) ob (ob.1 _ (cofinal c m)) x y),r,
    enough_up f (monotone h (g d w) ob (ob.1 _ (cofinal d w)) z y) (q s u)⟩
end Brief824.Relative
