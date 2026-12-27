import IU4101TagTrace
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]
universe v
variable {U : Type v} [Membership U U] {i : U → V}

def Single (f : V) := ∀ x y z, val f x y → val f x z → y = z

theorem markerSingle (h : ZF U) {w j P M g f R l C d k : U}
    (plan : ParentPlan w j P) (mr : fam R (el l))
    (good : ∀ r q, val R r q → RankedRoster w C r q)
    (mm : Single M) (gg : Single g) (ff : Single f) {x y : U}
    (mk : SlotMarker M P R g f d k j x) (mk' : SlotMarker M P R g f d k j y) : x = y := by
  rcases mk with ⟨no,t⟩|⟨p,⟨a,b,r,z,u,c,v,w',tu,m⟩,t⟩ <;>
    rcases mk' with ⟨no',t'⟩|⟨p',⟨a',b',r',z',u',c',v',w'',tu',m'⟩,t'⟩
  · cases t with
    | root s l' =>
      cases t' with
      | root s' l'' => exact ff _ _ _ l' ((ff _ _ _ s' s) ▸ l'')
  · exact (no ⟨_,_,c'⟩).elim
  · exact (no' ⟨_,_,c⟩).elim
  · obtain ⟨rfl,rfl⟩ := plan.unique _ _ _ _ _ c c'
    have er := unique mr v' v
    subst r'
    have ez := unique (good _ _ v) w'' w'
    subst z'
    have eu := tupleEq h tu' tu
    subst u'
    have ep := mm _ _ _ m' m
    subst p'
    cases t with
    | child s l' =>
      cases t' with
      | child s' l'' => exact ff _ _ _ l' ((gg _ _ _ s' s) ▸ l'')

theorem entryAbs (e : Initial i) {g S p m n w : U} {g' : V}
    (t : Along i g g') (y : V) :
    PaddedEntry (i w) (i S) (i p) g' (i m) (i n) y ↔
      ∃ z, PaddedEntry w S p g m n z ∧ i z = y := by
  constructor
  · rintro (⟨v,rfl⟩|⟨k,kw,s,a⟩)
    · exact ⟨m,.inl ⟨(e.voidAbs _).mp v,rfl⟩,rfl⟩
    obtain ⟨l,sl,rfl⟩ := e.succBack s
    rcases a with ⟨no,rfl⟩|⟨yes,x,u,v⟩
    · exact ⟨m,.inr ⟨l,(e.mem _ _).mp kw,sl,.inl ⟨mt (e.mem _ _).mpr no,rfl⟩⟩,rfl⟩
    obtain ⟨q,vq,rfl⟩ := e.value u
    obtain ⟨z,hz,rfl⟩ := (t _ _).mp v
    exact ⟨z,.inr ⟨l,(e.mem _ _).mp kw,sl,.inr ⟨(e.mem _ _).mp yes,q,vq,hz⟩⟩,rfl⟩
  · rintro ⟨z,⟨v,rfl⟩|⟨k,kw,s,a⟩,rfl⟩
    · exact .inl ⟨(e.voidAbs _).mpr v,rfl⟩
    refine .inr ⟨_,(e.mem _ _).mpr kw,(e.succAbs _ _).mpr s,?_⟩
    rcases a with ⟨no,rfl⟩|⟨yes,x,u,v⟩
    · exact .inl ⟨mt (e.mem _ _).mp no,rfl⟩
    exact .inr ⟨(e.mem _ _).mpr yes,_,e.valUp u,alongUp t v⟩

theorem rankedUp (e : Initial i) {w C j f : U} {C' : V}
    (up : ∀ x, row C j x → row C' (i j) (i x)) (r : RankedRoster w C j f) :
    RankedRoster (i w) C' (i j) (i f) :=
  e.graphUp r (fun _ m => (e.mem _ _).mpr m) up (fun x => (e.down w x).mp)

theorem paddedUp (e : Initial i) {w C j S p g m f : U} {g' C' : V}
    (up : ∀ x, row C j x → row C' (i j) (i x)) (t : Along i g g')
    (p' : PaddedOutput w C j S p g m f) :
    PaddedOutput (i w) C' (i j) (i S) (i p) g' (i m) (i f) := by
  refine ⟨rankedUp e up p'.1,?_⟩
  intro n y
  constructor
  · intro v
    obtain ⟨a,b,u,rfl,rfl⟩ := e.back v
    obtain ⟨aw,l⟩ := (p'.2 _ _).mp u
    exact ⟨(e.mem _ _).mpr aw,(entryAbs e t _).mpr ⟨b,l,rfl⟩⟩
  · rintro ⟨nw,v⟩
    obtain ⟨a,aw,rfl⟩ := (e.down w n).mp nw
    obtain ⟨b,l,rfl⟩ := (entryAbs e t _).mp v
    exact e.valUp ((p'.2 _ _).mpr ⟨aw,l⟩)

theorem rosterUp (H : ZF V) (h : ZF U) (e : Initial i)
    {w C l j M P R D p g f d F₀ : U} {C' M' g' f' : V}
    (up : ∀ x, row C l x → row C' (i l) (i x))
    (prev : ∀ x, row C j x → row C' (i j) (i x))
    (plan : ParentPlan w j P) (mr : fam R (el l))
    (good : ∀ r q, val R r q → RankedRoster w C r q)
    (mD : Single D) (mm : Single M) (gg : Single g) (ff : Single f)
    (m : Along i M M') (u : Along i g g') (v : Along i f f')
    (ar : AddressedRoster w C l j M P R D p g f d F₀) :
    AddressedRoster (i w) C' (i l) (i j) M' (i P) (i R) (i D) (i p) g' f' (i d) (i F₀) := by
  refine ⟨rankedUp e up ar.1,?_⟩
  intro n y
  constructor
  · intro q
    obtain ⟨a,b,t,rfl,rfl⟩ := e.back q
    obtain ⟨aw,S,z,k,r,s⟩ := (ar.2 _ _).mp t
    exact ⟨(e.mem _ _).mpr aw,_,_,e.valUp k,(markerAbs H h e m u v _).mpr ⟨z,r,rfl⟩,
      paddedUp e prev u s⟩
  · rintro ⟨nw,S,z,k,r,s⟩
    obtain ⟨a,aw,rfl⟩ := (e.down w n).mp nw
    obtain ⟨T,l',rfl⟩ := e.value k
    obtain ⟨z',r',rfl⟩ := (markerAbs H h e m u v _).mp r
    obtain ⟨b,t⟩ := total ar.1 aw
    obtain ⟨_,T',q,k',q',s'⟩ := (ar.2 _ _).mp t
    have eq := mD _ _ _ k' l'
    subst T'
    have eq' := markerSingle h plan mr good mm gg ff q' r'
    subst q
    have a' := paddedUp e prev u s'
    have yb := graphValUnique H s.1 a'.1 (fun k' r'' => (s.2 k' r'').trans (a'.2 k' r'').symm)
    exact yb.symm ▸ e.valUp t
end IU4101.Charts
