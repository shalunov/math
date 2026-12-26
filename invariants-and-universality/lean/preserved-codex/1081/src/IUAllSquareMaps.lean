import IUAllInj

/-!
Basic operations on injections in a transitive model. The graphs of
composites, converse relations and squares are bounded separations.
-/

set_option autoImplicit false
noncomputable section

namespace IU1081.Square
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet IU1082 IU1082.Conventional

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either
local infixr:25 " ⟹ₘ " => implies

abbrev Z := ZFSet.{0}

def arg (i : ℕ) : Tm := fun n => .var (n+i)

def graphF (f : Tm → Tm → Fm) : Formula :=
  (Eb (arg 1) fun x => Eb (arg 2) fun y => arg 0 ≐ₘ pack x y ∧ₘ f x y) 0

def Emb (M X Y : Z) : Prop := ∃ F ∈ M, Inj X Y F

variable {M X Y W F : Z} (B : BoundedOps M)

theorem Emb.infinite (e : Emb M X Y) (hi : Infinite (↥X)) : Infinite (↥Y) := by
  obtain ⟨G,_,f⟩ := e
  choose g hg eg using fun x : ↥X => f.1 x.val x.property
  apply Infinite.of_injective (fun x : ↥X => (⟨g x,hg x⟩ : ↥Y))
  intro x z h
  have eq : g x = g z := congrArg Subtype.val h
  exact Subtype.ext (f.2.2 _ (hg z) _ x.property _ z.property (eq ▸ eg x) (eg z))

include B

theorem relation (hx : X ∈ M) (hy : Y ∈ M) (v : List Z) (hv : ∀ z ∈ v, z ∈ M)
    (f : Tm → Tm → Fm) (hb : isBounded (graphF f)) (r : Z → Z → Prop)
    (ev : ∀ x y e, (f (bound 0) (bound 1) 2).eval M (y :: x :: e :: X :: Y :: v) ↔ r x y) :
    ∃ G ∈ M, ∀ x ∈ X, ∀ y ∈ Y, pair x y ∈ G ↔ r x y := by
  let p (e : Z) := ∃ x ∈ X, ∃ y ∈ Y, e = pair x y ∧ r x y
  have hv' : ∀ t ∈ X :: Y :: v, t ∈ M := by
    simp only [List.mem_cons]
    rintro _ (rfl|rfl|h)
    · exact hx
    · exact hy
    · exact hv _ h
  have hg := B.transfer _ hb _ hv' (B.prod hx hy) p (by
    intro e _
    change (∃ x ∈ X, ∃ y ∈ Y, e = pair x y ∧
      (f (bound 0) (bound 1) 2).eval M (y :: x :: e :: X :: Y :: v)) ↔ p e
    simp only [ev,p])
  refine ⟨_,hg,fun x h y k => ?_⟩
  rw [mem_sep,and_iff_right (pair_mem_prod.mpr ⟨h,k⟩)]
  constructor
  · rintro ⟨u,_,w,_,eq,hw⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact hw
  · exact fun he => ⟨_,h,_,k,rfl,he⟩

theorem reverse (hx : X ∈ M) (hy : Y ∈ M) (hf : F ∈ M) (f : Inj X Y F)
    (onto : ∀ y ∈ Y, ∃ x ∈ X, pair x y ∈ F) : Emb M Y X := by
  obtain ⟨G,hG,g⟩ := relation B hy hx [F] (by simpa using hf)
    (fun x y => pack y x ∊ₘ arg 3) (by decide) (fun y x => pair x y ∈ F) (fun _ _ _ => Iff.rfl)
  refine ⟨G,hG,?_,?_,?_⟩
  · intro y h
    obtain ⟨x,k,e⟩ := onto y h
    exact ⟨x,k,(g _ h _ k).mpr e⟩
  · exact fun y h x k z l e e' => f.2.2 y h x k z l ((g _ h _ k).mp e) ((g _ h _ l).mp e')
  · exact fun x h y k z l e e' => f.2.1 x h y k z l ((g _ k _ h).mp e) ((g _ l _ h).mp e')

theorem comp (hx : X ∈ M) (hy : Y ∈ M) (hw : W ∈ M)
    (f : Emb M X Y) (g : Emb M Y W) : Emb M X W := by
  obtain ⟨U,hU,u⟩ := f
  obtain ⟨V,hV,v⟩ := g
  obtain ⟨G,hG,r⟩ := relation B hx hw [Y,U,V] (by simp [hy,hU,hV])
    (fun x z => Eb (arg 3) fun y => pack x y ∊ₘ arg 4 ∧ₘ pack y z ∊ₘ arg 5)
    (by decide) (fun x z => ∃ y ∈ Y, pair x y ∈ U ∧ pair y z ∈ V) (fun _ _ _ => Iff.rfl)
  refine ⟨G,hG,?_,?_,?_⟩
  · intro x h
    obtain ⟨y,k,e⟩ := u.1 _ h
    obtain ⟨z,l,d⟩ := v.1 _ k
    exact ⟨z,l,(r _ h _ l).mpr ⟨y,k,e,d⟩⟩
  · intro x h y k z l e d
    obtain ⟨a,ha,ua,va⟩ := (r _ h _ k).mp e
    obtain ⟨b,hb,ub,vb⟩ := (r _ h _ l).mp d
    obtain rfl := u.2.1 _ h _ ha _ hb ua ub
    exact v.2.1 _ ha _ k _ l va vb
  · intro y h x k z l e d
    obtain ⟨a,ha,ua,va⟩ := (r _ k _ h).mp e
    obtain ⟨b,hb,ub,vb⟩ := (r _ l _ h).mp d
    obtain rfl := v.2.2 _ h _ ha _ hb va vb
    exact u.2.2 _ ha _ k _ l ua ub

def liftRel (X Y X' Y' U V p q : Z) : Prop :=
  ∃ a ∈ X, ∃ b ∈ X', ∃ c ∈ Y, ∃ d ∈ Y', p = pair a b ∧ q = pair c d ∧
    pair a c ∈ U ∧ pair b d ∈ V

theorem lift {X' Y' : Z} (hx : X ∈ M) (hy : Y ∈ M) (hx' : X' ∈ M) (hy' : Y' ∈ M)
    (f : Emb M X Y) (g : Emb M X' Y') : Emb M (prod X X') (prod Y Y') := by
  obtain ⟨U,hU,u⟩ := f
  obtain ⟨V,hV,v⟩ := g
  obtain ⟨G,hG,r⟩ := relation B (B.prod hx hx') (B.prod hy hy') [X,X',Y,Y',U,V]
    (by simp [hx,hx',hy,hy',hU,hV])
    (fun p q => Eb (arg 3) fun a => Eb (arg 4) fun b => Eb (arg 5) fun c => Eb (arg 6) fun d =>
      p ≐ₘ pack a b ∧ₘ q ≐ₘ pack c d ∧ₘ pack a c ∊ₘ arg 7 ∧ₘ pack b d ∊ₘ arg 8)
    (by decide) (liftRel X Y X' Y' U V) (fun _ _ _ => Iff.rfl)
  refine ⟨G,hG,?_,?_,?_⟩
  · intro p hp
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp hp
    obtain ⟨c,hc,ac⟩ := u.1 _ ha
    obtain ⟨d,hd,bd⟩ := v.1 _ hb
    have hq := pair_mem_prod.mpr ⟨hc,hd⟩
    exact ⟨_,hq,(r _ hp _ hq).mpr ⟨a,ha,b,hb,c,hc,d,hd,rfl,rfl,ac,bd⟩⟩
  · intro p hp q hq t ht pq pt
    obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl,rfl,ac,bd⟩ := (r _ hp _ hq).mp pq
    obtain ⟨a',_,b',_,e,he,k,hk,eq,rfl,ae,bk⟩ := (r _ hp _ ht).mp pt
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact pair_inj.mpr ⟨u.2.1 _ ha _ hc _ he ac ae,v.2.1 _ hb _ hd _ hk bd bk⟩
  · intro q hq p hp t ht pq tq
    obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl,rfl,ac,bd⟩ := (r _ hp _ hq).mp pq
    obtain ⟨e,he,k,hk,c',_,d',_,rfl,eq,ec,kd⟩ := (r _ ht _ hq).mp tq
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact pair_inj.mpr ⟨u.2.2 _ hc _ ha _ he ac ec,v.2.2 _ hd _ hb _ hk bd kd⟩

end IU1081.Square
