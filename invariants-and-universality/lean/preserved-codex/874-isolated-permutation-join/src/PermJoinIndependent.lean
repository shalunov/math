import PermJoinFiber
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
variable {T j s i s' Z' A A' : M.obj}
include z

theorem unpacked (hd : M.Map δ U K) (hy : Independent M U K δ C T y) :
    ∃ x, M.Map x U C ∧ Pack M K δ x y := by
  let B := Link.carrier z
  let r (i w) := ∃ j t, M.atPair δ i j ∧ M.atPair y j t ∧ M.atPair t i w
  have dr : D (base B).up (fun a => r a.1 a.2) := by
    unfold r IU16410.Sets.atPair
    fo
  have e (i) (m : M.mem i U) (w) : r i w ↔ M.atPair (M.app y (M.app δ i)) i w := by
    constructor
    · rintro ⟨j,t,u,v,h⟩
      rw [z.app_eq hd u,z.app_eq hy.1 v]
      exact h
    · exact fun h => ⟨_,_,(hd.2 _ m).2,(hy.1.2 _ (hd.2 _ m).1).2,h⟩
  have tot (i) (m : M.mem i U) : ∃ w, M.mem w C ∧ r i w := by
    obtain ⟨E,q⟩ := fiber_exists z U δ (M.app δ i)
    have a' := (hy.2 _ (hd.2 _ m).1 E q).2 _ ((q _).mpr ⟨m,(hd.2 _ m).2⟩)
    exact ⟨_,a'.1,(e i m _).mpr a'.2⟩
  obtain ⟨x,hx,k⟩ := unique_graph z dr tot (by
    intro i m v _ a' w _ b'
    obtain ⟨E,q⟩ := fiber_exists z U δ (M.app δ i)
    have u := hy.2 _ (hd.2 _ m).1 E q
    exact (z.app_eq u ((e _ m _).mp b')).symm.trans (z.app_eq u ((e _ m _).mp a')))
  refine ⟨x,hx,?_⟩
  intro j m
  obtain ⟨E,q⟩ := fiber_exists z U δ j
  have u := hy.2 _ m E q
  have read (i) (n : M.mem i E) : M.app (M.app y j) i = M.app x i := by
    obtain ⟨p,h⟩ := (q _).mp n
    have v := (e i p _).mp (k i p)
    rw [z.app_eq hd h] at v
    exact z.app_eq u v
  refine ⟨_,(hy.1.2 _ m).2,?_⟩
  intro t
  constructor
  · intro h
    obtain ⟨i,n,rfl⟩ := u.1 _ h
    rw [read i n]
    exact ⟨(hx.2 _ ((q _).mp n).1).2,i,_,rfl,((q _).mp n).2⟩
  · rintro ⟨v,i,w,rfl,a'⟩
    obtain ⟨l,n,eq⟩ := hx.1 _ v
    obtain ⟨rfl,rfl⟩ := z.orderedEq eq
    have ni := (q i).mpr ⟨n,a'⟩
    rw [← read i ni]
    exact (u.2 _ ni).2

theorem block_bijection (hd : M.Map δ U K) (ht : product M U C T)
    (hz : maps M U C Z) :
    ∃ Y f, (∀ y, M.mem y Y ↔ Independent M U K δ C T y) ∧
      M.Map f Z Y ∧ M.InjOn f Z ∧ M.Onto f Z Y ∧
      ∀ x, M.mem x Z → Pack M K δ x (M.app f x) := by
  obtain ⟨D₀,hD⟩ := z.maps_exists K (M.power T)
  let B := Link.carrier z
  obtain ⟨f,hf,spec⟩ := unique_graph z (X:=Z) (Y:=D₀) (R:=Pack M K δ)
    (dPack K δ (V.root B).up (V.last _)) (by
      intro x n
      obtain ⟨y,hy,k⟩ := packed z ht ((hz _).mp n) K δ
      exact ⟨y,(hD _).mpr hy,k⟩) (by
      intro x _ y n a' w m b'
      apply z.mapext ((hD _).mp m) ((hD _).mp n)
      intro j u
      obtain ⟨_,c,p⟩ := a' _ u
      obtain ⟨_,v,q⟩ := b' _ u
      rw [z.app_eq ((hD _).mp m) v,z.app_eq ((hD _).mp n) c]
      exact z.ext _ _ fun t => (q t).trans (p t).symm)
  obtain ⟨Y,defY⟩ := IU823FO.replace (M:=B) Z ((V.const f).rd (V.root B))
  have img (y) : M.mem y Y ↔ ∃ x, M.mem x Z ∧ y = M.app f x := by
    rw [defY]
    apply exists_congr
    intro x
    apply and_congr_right
    intro m
    rw [Link.on_map (B:=B) z hf m]
  have mp (x) (m : M.mem x Z) := (hD _).mp (hf.2 _ m).1
  refine ⟨Y,f,?_,⟨hf.1,fun x m => ⟨(img _).mpr ⟨x,m,rfl⟩,(hf.2 _ m).2⟩⟩,?_,?_,spec⟩
  · intro y
    rw [img]
    constructor
    · rintro ⟨x,m,rfl⟩
      exact ⟨mp _ m,fun j u _ q => (pack_read z ((hz _).mp m) (mp _ m) (spec _ m) u q).1⟩
    · intro h
      obtain ⟨x,hx,v⟩ := unpacked z hd h
      have m := (hz _).mpr hx
      refine ⟨x,m,z.mapext h.1 (mp _ m) ?_⟩
      intro j u
      obtain ⟨_,c,p⟩ := v _ u
      obtain ⟨_,a',q⟩ := spec _ m _ u
      rw [z.app_eq h.1 c,z.app_eq (mp _ m) a']
      exact z.ext _ _ fun t => (p t).trans (q t).symm
  · intro x y m n eq
    apply z.mapext ((hz _).mp m) ((hz _).mp n)
    intro i u
    obtain ⟨E,q⟩ := fiber_exists z U δ (M.app δ i)
    have t := (q i).mpr ⟨u,(hd.2 _ u).2⟩
    rw [← (pack_read z ((hz _).mp m) (mp _ m) (spec _ m) (hd.2 _ u).1 q).2 _ t,eq,
      (pack_read z ((hz _).mp n) (mp _ n) (spec _ n) (hd.2 _ u).1 q).2 _ t]
  · intro y n
    obtain ⟨x,m,v⟩ := (img _).mp n
    exact ⟨x,m,v.symm⟩

/-- Restrict any internal bijection to an arbitrary internal event. -/
theorem event_size (hf : M.Map f X Y) (inj : M.InjOn f X) (sur : M.Onto f X Y)
    (sa : M.sub A Y) : ∃ E, (∀ x, M.mem x E ↔ M.mem x X ∧ M.mem (M.app f x) A) ∧
        M.Equinum E A := by
  obtain ⟨E,se,p⟩ := z.preimage hf A
  obtain ⟨g,hg,e⟩ := z.restrict hf se (D:=A) (fun x m => (p _ (se _ m)).mp m)
  refine ⟨E,fun x => ⟨fun m => ⟨se _ m,(p _ (se _ m)).mp m⟩,
    fun h => (p _ h.1).mpr h.2⟩,g,hg,?_,?_⟩
  · intro x y m n a'
    rw [e _ m,e _ n] at a'
    exact inj _ _ (se _ m) (se _ n) a'
  · intro y m
    obtain ⟨x,n,rfl⟩ := sur y (sa _ m)
    have w := (p _ n).mpr m
    exact ⟨_,w,e _ w⟩
end IU874.PermJoin
