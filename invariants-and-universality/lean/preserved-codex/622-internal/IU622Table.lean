import IU622Lex
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000
open IU16410
universe u
namespace IU622
variable {M : Sets.{u}} {A : Type u}

/-- Build an actual incidence table by separation of bounded pairs. -/
theorem table (Z : ZF M) (l r : M.obj) (s : Nat → M.obj) (p : M.obj → M.obj → Prop)
    (d : D (M:=M) ⟨fun a : M.obj × M.obj × M.obj => push a.2.2 (push a.2.1 (push a.1 s))⟩
      (fun a => p a.2.1 a.2.2))
    (b : ∀ x y, p x y → M.mem x l ∧ M.mem y r) :
    ∃ T, (∀ x y, M.atPair T x y ↔ p x y) ∧
      ∀ z, M.mem z T → ∃ x y, z = M.ordered x y ∧ p x y := by
  let e : Env M M.obj := ⟨fun a => push a s⟩
  have h : D e (fun z => ∃ x y, z = M.ordered x y ∧ p x y) := by
    apply D.ex
    apply D.ex
    have X : V e id := ⟨0,fun _ => rfl⟩
    apply D.and (V.ordered Z (last e).up (last e.up) X.up.up)
    obtain ⟨f,hf⟩ := d
    exact ⟨f,fun a => hf (a.1.1,a.1.2,a.2)⟩
  obtain ⟨T,hT⟩ := separate Z s (box M l r) _ h
  refine ⟨T,?_,fun _ h' => ((hT _).mp h').2⟩
  intro x y
  constructor
  · intro k
    obtain ⟨_,x',y',e',k'⟩ := (hT _).mp k
    obtain ⟨rfl,rfl⟩ := ord_inj Z e'
    exact k'
  · intro k
    exact (hT _).mpr ⟨box_mem Z (b x y k).1 (b x y k).2,x,y,rfl,k⟩

def entry (M : Sets) (m i n a t : M.obj) :=
  M.ordered (M.ordered (M.ordered (M.ordered m i) n) a) t

def Test (M : Sets) (u : Mode) (E C D F δ κ ω m i n a t x y : M.obj) : Prop :=
  M.mem m ω ∧ M.mem i δ ∧ M.mem n ω ∧ M.Map a n κ ∧ M.Map t n m ∧ M.Onto t n m ∧
  M.Map x m C ∧ M.mem y C ∧ Bad M u E C D F i n a t x y

def InTable (M : Sets) (u : Mode) (E C D F δ κ ω p q : M.obj) : Prop :=
  ∃ m i n a t x y, p = entry M m i n a t ∧ q = M.ordered x y ∧
    Test M u E C D F δ κ ω m i n a t x y

variable {e : Env M A} {m i n a t x y p q E C d f δ κ o : A → M.obj}
theorem V.entry (Z : ZF M) (hm : V e m) (hi : V e i) (hn : V e n) (ha : V e a)
    (ht : V e t) (hp : V e p) :
    D e (fun v => p v = IU622.entry M (m v) (i v) (n v) (a v) (t v)) := by
  have h : D e (fun v => ∃ j k l, j = M.ordered (m v) (i v) ∧ k = M.ordered j (n v) ∧
      l = M.ordered k (a v) ∧ p v = M.ordered l (t v)) := by
    apply D.ex
    apply D.ex
    apply D.ex
    have j := (last e).up.up
    have k := (last e.up).up
    have l := last e.up.up
    apply D.and (V.ordered Z hm.up.up.up hi.up.up.up j)
    apply D.and (V.ordered Z j hn.up.up.up k)
    exact (V.ordered Z k ha.up.up.up l).and (V.ordered Z l ht.up.up.up hp.up.up.up)
  exact h.congr fun _ => ⟨fun ⟨_,_,_,rfl,rfl,rfl,H⟩ => H,fun H => ⟨_,_,_,rfl,rfl,rfl,H⟩⟩

theorem V.test (Z : ZF M) (u : Mode) (hE : V e E) (hC : V e C) (hd : V e d)
    (hf : V e f) (hδ : V e δ) (hk : V e κ) (ho : V e o)
    (hm : V e m) (hi : V e i) (hn : V e n) (ha : V e a) (ht : V e t)
    (hx : V e x) (hy : V e y) :
    D e (fun v => Test M u (E v) (C v) (d v) (f v) (δ v) (κ v) (o v)
      (m v) (i v) (n v) (a v) (t v) (x v) (y v)) := by
  have h := V.onto Z ht hn hm
  have sur : D e (fun v => M.Map (t v) (n v) (m v) ∧ M.Onto (t v) (n v) (m v) ∧
      M.Map (x v) (m v) (C v) ∧ M.mem (y v) (C v) ∧
      Bad M u (E v) (C v) (d v) (f v) (i v) (n v) (a v) (t v) (x v) (y v)) :=
    (h.and ((V.map Z hx hm hC).and ((hy.mem hC).and
      (V.bad Z u hE hC hd hf hi hn ha ht hx hy)))).congr fun _ =>
      ⟨fun ⟨⟨l,r⟩,b⟩ => ⟨l,r,b⟩,fun ⟨l,r,b⟩ => ⟨⟨l,r⟩,b⟩⟩
  exact (hm.mem ho).and ((hi.mem hδ).and ((hn.mem ho).and ((V.map Z ha hn hk).and sur)))

theorem V.inTable (Z : ZF M) (u : Mode) (hE : V e E) (hC : V e C) (hd : V e d)
    (hf : V e f) (hδ : V e δ) (hk : V e κ) (ho : V e o) (hp : V e p) (hq : V e q) :
    D e (fun v => InTable M u (E v) (C v) (d v) (f v) (δ v) (κ v) (o v) (p v) (q v)) := by
  unfold InTable
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  have m' := (last e).up.up.up.up.up.up
  have i' := (last e.up).up.up.up.up.up
  have n' := (last e.up.up).up.up.up.up
  have a' := (last e.up.up.up).up.up.up
  have t' := (last e.up.up.up.up).up.up
  have x' := (last e.up.up.up.up.up).up
  have y' := last e.up.up.up.up.up.up
  apply D.and (V.entry Z m' i' n' a' t' hp.up.up.up.up.up.up.up)
  apply D.and (V.ordered Z x' y' hq.up.up.up.up.up.up.up)
  exact V.test Z u hE.up.up.up.up.up.up.up hC.up.up.up.up.up.up.up hd.up.up.up.up.up.up.up
    hf.up.up.up.up.up.up.up hδ.up.up.up.up.up.up.up hk.up.up.up.up.up.up.up ho.up.up.up.up.up.up.up
    m' i' n' a' t' x' y'

theorem decode (Z : ZF M) {u : Mode} {E C d f δ κ o m i n a t x y : M.obj} :
    InTable M u E C d f δ κ o (entry M m i n a t) (M.ordered x y) ↔
    Test M u E C d f δ κ o m i n a t x y := by
  constructor
  · rintro ⟨m',i',n',a',t',x',y',h,g,H⟩
    obtain ⟨h₁,rfl⟩ := ord_inj Z h
    obtain ⟨h₂,rfl⟩ := ord_inj Z h₁
    obtain ⟨h₃,rfl⟩ := ord_inj Z h₂
    obtain ⟨rfl,rfl⟩ := ord_inj Z h₃
    obtain ⟨rfl,rfl⟩ := ord_inj Z g
    exact H
  · exact fun h => ⟨_,_,_,_,_,_,_,rfl,rfl,h⟩

variable {u : Mode}
namespace Data
variable (L : Data M u)

def entries : M.obj :=
  box M (box M (box M (box M M.omega L.δ) M.omega)
    (M.power (box M M.omega L.κ))) (M.power (box M M.omega M.omega))

def points : M.obj := box M (M.power (box M M.omega L.C)) L.C

theorem incidence (Z : ZF M) :
    ∃ G, (∀ p q, M.atPair G p q ↔ InTable M u L.E L.C L.D L.F L.δ L.κ M.omega p q) ∧
      ∀ z, M.mem z G → ∃ p q, z = M.ordered p q ∧
        InTable M u L.E L.C L.D L.F L.δ L.κ M.omega p q := by
  let s := push L.E (push L.C (push L.D (push L.F (push L.δ (push L.κ (fun _ => M.omega))))))
  apply table Z L.entries L.points s
  · exact V.inTable Z u ⟨3,fun _ => rfl⟩ ⟨4,fun _ => rfl⟩ ⟨5,fun _ => rfl⟩ ⟨6,fun _ => rfl⟩
      ⟨7,fun _ => rfl⟩ ⟨8,fun _ => rfl⟩ ⟨9,fun _ => rfl⟩ ⟨1,fun _ => rfl⟩ ⟨0,fun _ => rfl⟩
  · rintro _ _ ⟨m,i,n,a,t,x,y,rfl,rfl,hm,hi,hn,ha,ht,_,hx,hy,_⟩
    have ta := map_bound Z ha (nat_sub Z _ hn)
    have tt : M.mem t (M.power (box M M.omega M.omega)) := by
      apply (Z.power _ _).mpr
      intro z hz
      obtain ⟨j,hj,rfl⟩ := ht.1 _ hz
      exact box_mem Z (nat_sub Z _ hn _ hj) (nat_sub Z _ hm _ (ht.2 _ hj).1)
    exact ⟨box_mem Z (box_mem Z (box_mem Z (box_mem Z hm hi) hn) ta) tt,
      box_mem Z (map_bound Z hx (nat_sub Z _ hm)) hy⟩

end Data
end IU622
