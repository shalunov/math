import PermJoinPieces
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
open IU16410 Classical
noncomputable section
universe u
namespace IU874.PermJoin
variable {M : Sets.{u}} (z : ZF M)
variable {C I J a b G H U K L δ F Q X Y P W R S Z E d f : M.obj}
variable {x y g h q r w o p t : M.obj}

open IU823FO
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ} {u v l : Γ → B.obj}
variable {T j s i s' : M.obj}

def Fiber (M : Sets.{u}) (U δ j E : M.obj) :=
  ∀ i, M.mem i E ↔ M.mem i U ∧ M.atPair δ i j

def Slice (M : Sets.{u}) (δ j x s : M.obj) :=
  ∀ t, M.mem t s ↔ M.mem t x ∧ ∃ i w, t = M.ordered i w ∧ M.atPair δ i j

def Pack (M : Sets.{u}) (K δ x y : M.obj) :=
  ∀ j, M.mem j K → ∃ s, M.atPair y j s ∧ Slice M δ j x s

def Independent (M : Sets.{u}) (U K δ C T y : M.obj) :=
  M.Map y K (M.power T) ∧
    ∀ j, M.mem j K → ∀ E, Fiber M U δ j E → M.Map (M.app y j) E C

theorem dSlice (δ : B.obj) (dj : V A l) (dx : V A u) (ds : V A v) :
    D A (fun t => Slice B.toSets δ (l t) (u t) (v t)) := by
  unfold Slice IU16410.Sets.atPair
  fo

theorem dPack (K δ : B.obj) (dx : V A u) (dy : V A v) :
    D A (fun t => Pack B.toSets K δ (u t) (v t)) := by
  unfold Pack
  apply D.all
  refine ((V.last _).mem (V.const K)).imp ?_
  apply D.ex
  exact (atD dy.up.up (V.last _).up (V.last _)).and
    (dSlice δ (V.last _).up dx.up.up (V.last _))

include z
theorem fiber_exists (U δ j : M.obj) : ∃ E, Fiber M U δ j E := by
  let B := Link.carrier z
  have p : D (base B) (fun i => M.atPair δ i j) := by
    unfold IU16410.Sets.atPair
    fo
  exact IU823FO.sep U p

theorem fiber_partition (hd : M.Map δ U K) (hs : M.Onto δ U K) (m : M.mem j K)
    (he : Fiber M U δ j E) :
    (∃ i, M.mem i E) ∧ M.sub E U ∧
    (∀ i, M.mem i U → (M.mem i E ↔ M.app δ i = j)) ∧
    ∀ k D, Fiber M U δ k D → j ≠ k → ∀ i, M.mem i E → ¬ M.mem i D := by
  obtain ⟨i,u,e⟩ := hs _ m
  refine ⟨⟨i,(he _).mpr ⟨u,(z.graph_iff hd u).mpr e⟩⟩,fun _ h => ((he _).mp h).1,?_,?_⟩
  · intro v t
    rw [he,and_iff_right t,z.graph_iff hd t]
  · intro k D k' ne v a' b'
    exact ne ((z.app_eq hd ((he _).mp a').2).symm.trans (z.app_eq hd ((k' _).mp b').2))

theorem slice_exists (ht : product M U C T) (hx : M.Map x U C) (δ j : M.obj) :
    ∃ s, M.mem s (M.power T) ∧ Slice M δ j x s := by
  let B := Link.carrier z
  have p : D (base B) (fun t => ∃ i w, t = M.ordered i w ∧ M.atPair δ i j) := by
    unfold IU16410.Sets.atPair
    fo
  obtain ⟨s,r⟩ := IU823FO.sep x p
  refine ⟨s,(z.power_spec _ _).mpr ?_,r⟩
  intro t m
  obtain ⟨i,n,rfl⟩ := hx.1 _ ((r _).mp m).1
  exact (ht _).mpr ⟨_,_,n,(hx.2 _ n).1,rfl⟩

theorem slice_read (hx : M.Map x U C) (he : Fiber M U δ j E)
    (s' : Slice M δ j x s) : M.Map s E C ∧ ∀ i, M.mem i E → M.app s i = M.app x i := by
  have g (i) (m : M.mem i E) : M.atPair s i (M.app x i) :=
    (s' _).mpr ⟨(hx.2 _ ((he _).mp m).1).2,i,_,rfl,((he _).mp m).2⟩
  have k (i) (m : M.mem i E) : M.app s i = M.app x i :=
    z.application _ _ _ (g i m) (fun _ a' => (z.app_eq hx ((s' _).mp a').1).symm)
  refine ⟨⟨?_,?_⟩,k⟩
  · intro t n
    obtain ⟨t',i,w,rfl,h⟩ := (s' t).mp n
    obtain ⟨l,lm,e⟩ := hx.1 _ t'
    obtain ⟨rfl,rfl⟩ := z.orderedEq e
    have m := (he _).mpr ⟨lm,h⟩
    exact ⟨_,m,by rw [k i m]⟩
  · intro i m
    rw [k _ m]
    exact ⟨(hx.2 _ ((he _).mp m).1).1,g i m⟩

theorem packed (ht : product M U C T) (hx : M.Map x U C) (K δ : M.obj) :
    ∃ y, M.Map y K (M.power T) ∧ Pack M K δ x y := by
  let B := Link.carrier z
  obtain ⟨y,hy,e⟩ := unique_graph z (X:=K) (R:=fun j s => Slice M δ j x s)
    (dSlice δ (V.root B).up (V.const x) (V.last _)) (fun j _ => slice_exists z ht hx δ j)
    (fun _ _ _ _ p _ _ q => z.ext _ _ fun t => (q t).trans (p t).symm)
  exact ⟨y,hy,fun j m => ⟨_,(hy.2 _ m).2,e j m⟩⟩

theorem pack_read (hx : M.Map x U C) (hy : M.Map y K (M.power T))
    (h : Pack M K δ x y) (m : M.mem j K) (he : Fiber M U δ j E) :
    M.Map (M.app y j) E C ∧ ∀ i, M.mem i E → M.app (M.app y j) i = M.app x i := by
  obtain ⟨s,g,e⟩ := h j m
  rw [z.app_eq hy g]
  exact slice_read z hx he e
end IU874.PermJoin
