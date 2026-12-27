import PermJoinOuter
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
variable {T n k V₀ X' : M.obj}

def Reindex (M : Sets.{u}) (I g x y : M.obj) :=
  ∀ i, M.mem i I → M.app y i = M.app x (M.app g i)

include z
theorem row_shift (gm : M.Map g I I) (go : M.Onto g I I) (hx : maps M I C X) :
    ∃ f, M.Map f X X ∧ M.InjOn f X ∧ ∀ x, M.mem x X → Reindex M I g x (M.app f x) := by
  let B := Link.carrier z
  let r (x y) := ∀ i, M.mem i I → ∃ j v, M.atPair g i j ∧ M.atPair x j v ∧ M.atPair y i v
  have dr : D (base B).up (fun t => r t.1 t.2) := by
    unfold r IU16410.Sets.atPair
    fo
  have v (x y) (a' : M.mem x X) (b' : M.mem y X) (t : r x y) : Reindex M I g x y := by
    intro i m
    obtain ⟨_,_,u,w,e⟩ := t i m
    rw [z.app_eq gm u,z.app_eq ((hx _).mp a') w,z.app_eq ((hx _).mp b') e]
  obtain ⟨f,hf,e⟩ := unique_graph z (X:=X) (Y:=X) dr (by
    intro x m
    have a' := (hx _).mp m
    obtain ⟨y,ym,a⟩ := z.compose gm a'
    exact ⟨y,(hx _).mpr ym,fun i n => ⟨_,_,(gm.2 _ n).2,
      (a'.2 _ (gm.2 _ n).1).2,(z.graph_iff ym n).mpr (a _ n)⟩⟩)
    (fun _ m _ n h _ t w => z.mapext ((hx _).mp t) ((hx _).mp n)
      (fun i k => (v _ _ m t w i k).trans (v _ _ m n h i k).symm))
  have c (x) (m : M.mem x X) := v _ _ m (hf.2 x m).1 (e _ m)
  refine ⟨f,hf,?_,c⟩
  intro x y m t h
  apply z.mapext ((hx _).mp m) ((hx _).mp t)
  intro i n
  obtain ⟨j,k,rfl⟩ := go i n
  rw [← c x m j k,h,c y t j k]

omit z in
theorem shift_open (gm : M.Map g I I) (hx : maps M I C X)
    (hf : M.Map f X X) (shift : ∀ x, M.mem x X → Reindex M I g x (M.app f x))
    (hu : OpenEvent M C I U) (sv : M.sub V₀ X)
    (pre : ∀ x, M.mem x X → (M.mem x V₀ ↔ M.mem (M.app f x) U)) :
    OpenEvent M C I V₀ := by
  intro v mv
  have m := sv _ mv
  obtain ⟨_,n,k,a'⟩ := hu _ ((pre v m).mp mv)
  refine ⟨(hx _).mp m,n,k,?_⟩
  intro w wm e
  have t := (hx _).mpr wm
  refine (pre _ t).mpr (a' _ ((hx _).mp (hf.2 _ t).1) ?_)
  intro j h
  rw [shift _ m j h,shift _ t j h]
  exact e _ (gm.2 _ h).1

theorem shift_contains (ig : M.Map h I I)
    (inv : ∀ i, M.mem i I → M.app h (M.app g i) = i)
    (rev : ∀ i, M.mem i I → M.app g (M.app h i) = i)
    (gm : M.Map g I I) (hx : maps M I C X) (hf : M.Map f X X)
    (shift : ∀ x, M.mem x X → Reindex M I g x (M.app f x))
    (pre : ∀ x, M.mem x X → (M.mem x V₀ ↔ M.mem (M.app f x) U))
    (e : Reindex M I g x y)
    (k : Contains M C I n V₀ x) : Contains M C I n U y := by
  intro v vm q
  obtain ⟨w,wm,d'⟩ := z.compose ig vm
  have t := (hx _).mpr wm
  have a' : M.app f w = v := by
    apply z.mapext ((hx _).mp (hf.2 _ t).1) vm
    intro i m
    rw [shift _ t _ m,d' _ (gm.2 _ m).1,inv _ m]
  rw [← a',← pre _ t]
  apply k w wm
  intro i m
  have r := q _ (ig.2 _ m).1
  have b' := rev i m
  rw [d' i m]
  rw [e _ (ig.2 _ m).1,b'] at r
  exact r

theorem lift_bound {A A' B B' D : M.obj}
    (ht : product M A D B) (ht' : product M A' D B')
    (hf : M.Map f A A') (inj : M.InjOn f A) (w : M.AtMost B' X) : M.AtMost B X := by
  obtain ⟨g,hg,gi⟩ := w
  obtain ⟨t,m,e⟩ := pair_transport z ht ht' hf
  obtain ⟨k,r,v⟩ := z.compose m hg
  refine ⟨k,r,?_⟩
  intro x y a' b' u
  rw [v _ a',v _ b'] at u
  have eq := gi _ _ (m.2 _ a').1 (m.2 _ b').1 u
  obtain ⟨s,p,w₁,w₂,rfl⟩ := (ht _).mp a'
  obtain ⟨s',p',w₃,w₄,rfl⟩ := (ht _).mp b'
  rw [e _ w₁ _ w₂,e _ w₃ _ w₄] at eq
  obtain ⟨l,rfl⟩ := z.orderedEq eq
  rw [inj _ _ w₁ w₃ l]

end IU874.PermJoin
