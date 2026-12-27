import IU4101BankUp
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]
universe v
variable {U : Type v} [Membership U U] {i : U → V}

theorem dataUp (e : Initial i) {w a x : U} (h : RawAddressData w a x) :
    RawAddressData (i w) (i a) (i x) := by
  refine ⟨e.graphUp h.family (fun _ m => (e.mem _ _).mpr m)
    (fun _ _ => trivial) (fun y => (e.down a y).mp),?_,?_,?_⟩
  · intro j f p z
    obtain ⟨l,g,m,rfl,rfl⟩ := e.back p
    exact e.graphUp (h.base l g m ((e.voidAbs l).mp z)) (fun _ n => (e.mem _ _).mpr n)
      (fun _ k => e.graphUp k (fun _ n => (e.mem _ _).mpr n) (fun b => (bitsAbs e b).mpr)
        (fun y => (e.down w y).mp)) (fun y => (e.down w y).mp)
  · intro j k f p s
    obtain ⟨l,g,m,rfl,rfl⟩ := e.back p
    obtain ⟨b,r,rfl⟩ := e.succBack s
    exact e.graphUp (h.successor l b g m r) (fun _ n => (e.mem _ _).mpr n)
      (fun _ n => e.subUp n) (fun y => (e.down w y).mp)
  · intro j f p z
    obtain ⟨l,g,m,rfl,rfl⟩ := e.back p
    exact e.graphUp (h.limit l g m ((e.limAbs l).mp z)) (fun _ n => (e.mem _ _).mpr n)
      (fun _ k => e.graphUp k (fun _ n => (e.mem _ _).mpr n) (fun _ n => (e.mem _ _).mpr n)
        (fun y => (e.down w y).mp)) (fun y => (e.down w y).mp)

theorem rawTestAbs (e : Initial i) (x j k n m : U) :
    RawTest (i x) (i j) (i k) (i n) (i m) ↔ RawTest x j k n m := by
  have ss : (∃ b, succ b (i j)) ↔ ∃ b, succ b j := by
    refine ⟨fun ⟨_,s⟩ => ?_,fun ⟨b,s⟩ => ⟨i b,(e.succAbs _ _).mpr s⟩⟩
    obtain ⟨b,t,_⟩ := e.succBack s
    exact ⟨b,t⟩
  have tail' (d : U) := or_congr
    (and_congr (or_congr (e.voidAbs j) (e.limAbs j)) (e.valAbs d n m))
    (and_congr ss (e.mem n d))
  constructor
  · rintro ⟨f,d,p,q,r⟩
    obtain ⟨g,v,rfl⟩ := e.value p
    obtain ⟨b,t,rfl⟩ := e.value q
    exact ⟨g,b,v,t,(tail' b).mp r⟩
  · rintro ⟨f,d,p,q,r⟩
    exact ⟨i f,i d,e.valUp p,e.valUp q,(tail' d).mpr r⟩

theorem coordUp (e : Initial i) {I S z u v t j l k n m : U}
    (p : CoordinateRead I S z u v t j l k n m) :
    CoordinateRead (i I) (i S) (i z) (i u) (i v) (i t) (i j) (i l) (i k) (i n) (i m) := by
  obtain ⟨q,h,b,s,a',d,g,r,x,y⟩ := p
  exact ⟨i q,i h,i b,(e.succAbs _ _).mpr s,e.valUp a',e.valUp d,e.valUp g,e.valUp r,
    e.valUp x,e.valUp y⟩

theorem coordBack (e : Initial i) {I S z u v t j : U} {l k n m : V}
    (p : CoordinateRead (i I) (i S) (i z) (i u) (i v) (i t) (i j) l k n m) :
    ∃ a b c d, CoordinateRead I S z u v t j a b c d ∧
      i a = l ∧ i b = k ∧ i c = n ∧ i d = m := by
  obtain ⟨q,h,f,s,p',y,g,r,x,t'⟩ := p
  obtain ⟨h',q',p'',rfl,rfl⟩ := e.back p'
  obtain ⟨a,f',ga,rfl,rfl⟩ := e.back g
  obtain ⟨b,rb,rfl⟩ := e.value r
  obtain ⟨c,xc,rfl⟩ := e.value x
  obtain ⟨d,td,rfl⟩ := e.value t'
  exact ⟨a,b,c,d,⟨q',h',f',(e.succAbs _ _).mp s,p'',(e.valAbs _ _ _).mp y,
    ga,rb,xc,td⟩,rfl,rfl,rfl,rfl⟩

def HasCoords (w X B I S z u v t : V) :=
  ∀ j W, val B j W ↔ j ∈ w ∧ IndexedRawCylinder X I S z u v t j W

theorem cylinderAbs (h : ZF U) (H : ZF V) (e : Initial i)
    {w X B I S z u v t j x : U} {X' B' : V}
    (l : HasCoords w X B I S z u v t)
    (r : HasCoords (i w) X' B' (i I) (i S) (i z) (i u) (i v) (i t))
    (p : x ∈ X) (p' : i x ∈ X') :
    row B' (i j) (i x) ↔ row B j x := by
  constructor
  · rintro ⟨W,k,y⟩
    obtain ⟨jw,d⟩ := (r _ _).mp k
    refine show ∃ Y, val B j Y ∧ x ∈ Y from ?_
    rcases d with ⟨a,b,c,d,idx,W'⟩|⟨no,rfl⟩
    · obtain ⟨a',b',c',d',idx',rfl,rfl,rfl,rfl⟩ := coordBack e idx
      obtain ⟨Y,q⟩ := rawCylinderExists h X a' b' c' d'
      exact ⟨Y,(l _ _).mpr ⟨(e.mem _ _).mp jw,.inl ⟨a',b',c',d',idx',(q Y).mpr rfl⟩⟩,
        ((q Y).mpr rfl x).mpr ⟨p,(rawTestAbs e _ _ _ _ _).mp ((W' _).mp y).2⟩⟩
    · exact ⟨_,(l _ _).mpr ⟨(e.mem _ _).mp jw,.inr ⟨fun ⟨_,_,_,_,c⟩ =>
        no ⟨_,_,_,_,coordUp e c⟩,rfl⟩⟩,p⟩
  · rintro ⟨W,k,y⟩
    obtain ⟨jw,d⟩ := (l _ _).mp k
    rcases d with ⟨a,b,c,d,idx,W'⟩|⟨no,rfl⟩
    · obtain ⟨Y,q⟩ := rawCylinderExists H X' (i a) (i b) (i c) (i d)
      exact ⟨Y,(r _ _).mpr ⟨(e.mem _ _).mpr jw,.inl ⟨_,_,_,_,coordUp e idx,(q Y).mpr rfl⟩⟩,
        ((q Y).mpr rfl _).mpr ⟨p',(rawTestAbs e _ _ _ _ _).mpr ((W' _).mp y).2⟩⟩
    · refine ⟨_,(r _ _).mpr ⟨(e.mem _ _).mpr jw,.inr ⟨?_,rfl⟩⟩,p'⟩
      rintro ⟨_,_,_,_,m⟩
      obtain ⟨a,b,c,d,t'',_⟩ := coordBack e m
      exact no ⟨a,b,c,d,t''⟩
end IU4101.Charts
