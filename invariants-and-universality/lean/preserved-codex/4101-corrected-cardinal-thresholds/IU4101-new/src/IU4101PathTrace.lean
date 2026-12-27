import IU4101SuccessorTrace
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]
universe v
variable {U : Type v} [Membership U U] {i : U → V}

theorem pathUp (H : ZF V) (h : ZF U) (e : Initial i) {w L W R j p f : U}
    (a : PathOutput w L W R j p f) :
    PathOutput (i w) (i L) (i W) (i R) (i j) (i p) (i f) := by
  refine ⟨e.graphUp a.1 (fun _ m => (e.mem _ _).mpr m)
    (fun _ _ => trivial) (fun y => (e.down w y).mp),?_⟩
  intro n y
  constructor
  · intro v
    obtain ⟨b,c,v',rfl,rfl⟩ := e.back v
    obtain ⟨bw,l,t,s,g,k,q,⟨d,dw,ds,pr⟩,u,x,y',z⟩ := (a.2 b c).mp v'
    exact ⟨(e.mem _ _).mpr bw,i l,i t,i s,i g,i k,(e.relAbs _ _ _ _).mpr q,
      ⟨i d,(e.mem _ _).mpr dw,(e.succAbs _ _).mpr ds,pastUp e pr⟩,e.valUp u,
      e.valUp x,e.valUp y',e.valUp z⟩
  · rintro ⟨nw,l,t,s,g,k,q,⟨d,dw,ds,pr⟩,u,x,y',z⟩
    obtain ⟨b,bw,rfl⟩ := (e.down _ _).mp nw
    obtain ⟨c,r,q',bc,rfl⟩ := e.relBack q
    have eq := e.one _ _ bc
    subst c
    obtain ⟨d',dw',rfl⟩ := (e.down _ _).mp dw
    obtain ⟨t',pr'⟩ := pastExists h p d'
    have et := pastUnique H pr (pastUp e pr')
    subst t
    obtain ⟨s',u',rfl⟩ := e.value u
    obtain ⟨k',x',rfl⟩ := e.value x
    obtain ⟨g',gy,rfl⟩ := e.value y'
    obtain ⟨y₀,z',rfl⟩ := e.value z
    exact e.valUp ((a.2 _ _).mpr ⟨bw,r,t',s',g',k',q',
      ⟨d',dw',(e.succAbs _ _).mp ds,pr'⟩,u',x',gy,z'⟩)

theorem limitUp (H : ZF V) (h : ZF U) (e : Initial i)
    {w C L W R j D F₀ : U} {C' : V}
    (up : ∀ x, row C j x → row C' (i j) (i x)) (gd : Single D)
    (r : AddressLimitRoster w C L W R j D F₀) :
    AddressLimitRoster (i w) C' (i L) (i W) (i R) (i j) (i D) (i F₀) := by
  refine ⟨rankedUp e up r.1,?_⟩
  intro n y
  constructor
  · intro v
    obtain ⟨b,c,v',rfl,rfl⟩ := e.back v
    obtain ⟨bw,p,k,s⟩ := (r.2 b c).mp v'
    exact ⟨(e.mem _ _).mpr bw,_,e.valUp k,pathUp H h e s⟩
  · rintro ⟨nw,p,k,s⟩
    obtain ⟨b,bw,rfl⟩ := (e.down _ _).mp nw
    obtain ⟨p',k',rfl⟩ := e.value k
    obtain ⟨c,t⟩ := total r.1 bw
    obtain ⟨_,q,l,a⟩ := (r.2 b c).mp t
    have eq := gd _ _ _ l k'
    subst q
    have a' := pathUp H h e a
    have yc := graphValUnique H s.1 a'.1 (fun k' r'' => (s.2 k' r'').trans (a'.2 k' r'').symm)
    exact yc.symm ▸ e.valUp t

theorem singleGraph {f : V} {A B : V → Prop} (m : graph f A B) : Single f :=
  fun _ _ _ => unique m

structure TagTrace (i : U → V) (G K M : U) (G' K' M' : V) : Prop where
  left : ∀ l g, val G l g → ∃ g', val G' (i l) g' ∧ Along i g g'
  right : ∀ l g, val K l g → ∃ g', val K' (i l) g' ∧ Along i g g'
  lift : Along i M M'
  uniqueLeft : ∀ l g, val G l g → Single g
  uniqueRight : ∀ l g, val K l g → Single g
  uniqueLift : Single M
end IU4101.Charts
