import DyaCarrier
/-! An edge in the second order is supported by a first assignment covering
the weaker condition's commitments and obeying every new prefix test. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}


variable {G : Set V.obj} {s H t K a b : V.obj}

def Active (V : ZFCModel.{0}) (o c s i x : V.obj) :=
  ∃ u, V.mem u c ∧ Out V o c s i x u

def Tests (V : ZFCModel.{0}) (o c s t x y : V.obj) :=
  ∀ i, V.mem i o → ¬Active V o c t i x →
    ∀ v, V.mem v c → Out V o c s i x v → MatchesWord V y v i

def Compare (V : ZFCModel.{0}) (o c f s H t K : V.obj) :=
  V.sub t s ∧ V.sub K H ∧ ∀ x, V.mem x K → ∃ y, V.mem y c ∧
    V.atPair f x y ∧ Tests V o c s t x y

def Edge (V : ZFCModel.{0}) (o c f z : V.obj) :=
  ∃ a b s H t K, z = V.ordered a b ∧ a = V.ordered s H ∧ b = V.ordered t K ∧
    Compare V o c f s H t K

theorem edge_pair (V : ZFCModel.{0}) (o c f s H t K : V.obj) :
    Edge V o c f (V.ordered (V.ordered s H) (V.ordered t K)) ↔ Compare V o c f s H t K := by
  constructor
  · rintro ⟨u,v,p,h,q,k,l,m,n,d⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) n
    exact d
  · exact fun h => ⟨_,_,_,_,_,_,rfl,rfl,rfl,h⟩

theorem dTests (V : ZFCModel.{0}) (o c s t x y : Nat) :
    V.D (fun u => Tests V (u o) (u c) (u s) (u t) (u x) (u y)) := by
  unfold Tests Active MatchesWord
  repeat first | apply dOut | apply D.atom | apply D.both | apply D.iff | apply D.neg
               | apply D.imp | apply D.some | apply D.every

theorem dCompare (V : ZFCModel.{0}) (o c f s h t k : Nat) :
    V.D (fun u => Compare V (u o) (u c) (u f) (u s) (u h) (u t) (u k)) := by
  unfold Compare
  repeat first | apply dTests | apply D.atPair | apply D.sub | apply D.atom | apply D.both
               | apply D.imp | apply D.some | apply D.every

theorem dEdge (V : ZFCModel.{0}) (o c f z : Nat) :
    V.D (fun u => Edge V (u o) (u c) (u f) (u z)) := by
  unfold Edge
  repeat first | apply dCompare | apply D.orderedEq | apply D.both | apply D.some

theorem tests_absolute {W : ZFCModel.{0}} (e : Inclusion V W) (o c s t x y : V.obj) :
    Tests W (e.j o) (e.j c) (e.j s) (e.j t) (e.j x) (e.j y) ↔ Tests V o c s t x y := by
  unfold Tests Active
  repeat first | apply transferOut | apply transferWord | apply imp_congr
               | (apply transferAll; intro) | (apply transferEx; intro) | exact Iff.rfl

theorem Compare.mono {p q : V.obj} (h : Compare V V.omega (C V) p s H t K)
    (sub : V.sub p q) : Compare V V.omega (C V) q s H t K := by
  refine ⟨h.1,h.2.1,?_⟩
  intro x hx
  obtain ⟨y,u,b,d⟩ := h.2.2 x hx
  exact ⟨y,u,sub _ b,d⟩

theorem compare_generic (A : Stock V) (g : Generic (first V) G)
    (ht : PairOK A t K) (s H : V.obj) :
    let e := emb g
    Compare (Ext g) (Ext g).omega (C (Ext g)) (F g) (e.j s) (e.j H) (e.j t) (e.j K) ↔
      ∃ p ∈ G, Compare V V.omega (C V) p s H t K := by
  intro e
  have eq : C (Ext g) = e.j (C V) := (real_space g).symm
  rw [eq]
  constructor
  · rintro ⟨b,u,law⟩
    obtain ⟨sub,n,hn,j⟩ := (A.handsets _).mp ht.2.1
    have sm : Count V K := trans (small_of_equinum j) (sub_bound (V.omega_ord.1 _ hn))
    obtain ⟨p,hp,all⟩ := meet_inputs g sub sm
    refine ⟨p,hp,(transferSub e _ _).mp b,(transferSub e _ _).mp u,?_⟩
    intro x hx
    obtain ⟨y,m,q,l⟩ := law _ ((e.mem _ _).mpr hx)
    obtain ⟨w,hw,rfl⟩ := (e.members _ _).mp m
    obtain ⟨r,hr,d⟩ := (f_bit g x w).mp q
    obtain ⟨v,hv⟩ := all _ hx
    have vw := unique_value g hp hv hr d
    exact ⟨w,hw,vw ▸ hv,(tests_absolute e _ _ _ _ _ _).mp l⟩
  · rintro ⟨p,hp,b,u,law⟩
    refine ⟨(transferSub e _ _).mpr b,(transferSub e _ _).mpr u,?_⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp hz
    obtain ⟨y,m,q,l⟩ := law x hx
    exact ⟨e.j y,(e.mem _ _).mpr m,(f_bit g x y).mpr ⟨p,hp,q⟩,
      (tests_absolute e _ _ _ _ _ _).mpr l⟩

def EdgeName (A : Stock V) (N : V.obj) :=
  ∃ X, V.Product A.Q A.Q X ∧ Hit V X N (fun z p => Edge V V.omega (C V) p z)

theorem edge_name (A : Stock V) : ∃ N, EdgeName A N := by
  obtain ⟨X,hX⟩ := V.cartesian A.Q A.Q
  obtain ⟨R,hR⟩ := V.relate X (pres V).carrier (push V.omega (V.env (C V)))
    (fun s => Edge V (s 2) (s 3) (s 1) (s 0)) (by apply dEdge)
  obtain ⟨N,hN⟩ := make_name hR
  exact ⟨N,X,hX,hN⟩

theorem support_exact (A : Stock V) {N : V.obj} (h : EdgeName A N)
    (hs : PairOK A s H) (ht : PairOK A t K) {p : V.obj} :
    (∃ u, Checked V (pres V).carrier (V.ordered (V.ordered s H) (V.ordered t K)) u ∧
      V.atPair N u p) ↔ Valid V p ∧ Compare V V.omega (C V) p s H t K := by
  obtain ⟨X,hX,hit⟩ := h
  constructor
  · rintro ⟨u,d,k⟩
    obtain ⟨v,x,_,j,m⟩ := hit.1 _ _ k
    refine ⟨v,?_⟩
    have eq := reflect (pres V) v d j (agree (pres V) v d d)
    rw [← eq] at m
    exact (edge_pair _ _ _ _ _ _ _ _).mp m
  · rintro ⟨v,e⟩
    exact hit.2.1 _ _ ((product_entry hX _ _).mpr
      ⟨(stock_pair A _ _).mpr hs,(stock_pair A _ _).mpr ht⟩) v
      ((edge_pair _ _ _ _ _ _ _ _).mpr e)

end IU13B2.Dyadic
