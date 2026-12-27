import O8111Determined

/-! Arbitrary internal maps, constructed from membership formulas by Replacement. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {A B X Y Z f g h p s x y : M.obj} {n m k : N M}


def Exact (M : Model.{u}) (X : M.obj) (F : M.obj → M.obj) (g : M.obj) :=
  ∀ z, M.mem z g ↔ ∃ x, M.mem x X ∧ z = M.ordered x (F x)

def Maps (M : Model.{u}) (X Y g : M.obj) :=
  Exact M X (read M g) g ∧ ∀ x, M.mem x X → M.mem (read M g x) Y

def draw (M : Model.{u}) (X : M.obj) (F : M.obj → M.obj) :=
  pick M.empty (Exact M X F)

theorem draw_spec {F : M.obj → M.obj} (X : M.obj) (v : V (base M) F) :
    Exact M X F (draw M X F) := by
  obtain ⟨r,e⟩ := replace X ((V.root M).ord v)
  have q : Exact M X F r := e
  rw [draw,pick_spec q (fun z t => M.ext _ _ fun w => (t w).trans (q w).symm)]
  exact q

theorem Exact.get {F : M.obj → M.obj} (e : Exact M X F g) (h : M.mem x X) :
    read M g x = F x := by
  apply pick_spec (p:=M.atPair g x) ((e _).mpr ⟨x,h,rfl⟩)
  intro z v
  obtain ⟨w,_,k⟩ := (e _).mp v
  obtain ⟨rfl,r⟩ := op_inj (M:=M) k
  exact r

theorem Exact.maps {F : M.obj → M.obj} (e : Exact M X F g)
    (w : ∀ x, M.mem x X → M.mem (F x) Y) : Maps M X Y g := by
  refine ⟨fun z => (e z).trans ?_,fun x h => by rw [e.get h]; exact w x h⟩
  exact exists_congr fun x => and_congr_right fun h => by rw [e.get h]

theorem Maps.ext (hf : Maps M X A f) (hg : Maps M X B g)
    (eq : ∀ x, M.mem x X → read M f x = read M g x) : f = g := by
  apply M.ext; intro z
  rw [hf.1,hg.1]
  exact exists_congr fun x => and_congr_right fun h => by rw [eq x h]

theorem Maps.domSub (hf : Maps M X A f) (hg : Maps M Y B f) : M.sub X Y := by
  intro x h
  obtain ⟨y,t,e⟩ := (hg.1 _).mp ((hf.1 _).mpr ⟨x,h,rfl⟩)
  exact (op_inj (M:=M) e).1.symm ▸ t

theorem Maps.bound (hf : Maps M X A f) (l : M.sub X Y) :
    M.mem f (M.power (M.power (M.power (M.sUnion (M.pair Y A))))) := by
  apply (M.power_spec _ _).mpr
  intro z h
  obtain ⟨x,t,rfl⟩ := (hf.1 _).mp h
  exact pair_bound ((M.union_spec _ _).mpr ⟨Y,(M.pair_spec _ _ _).mpr (.inl rfl),l x t⟩)
    ((M.union_spec _ _).mpr ⟨A,(M.pair_spec _ _ _).mpr (.inr rfl),hf.2 x t⟩)

theorem mapsD (u : V C a) (v : V C b) (w : V C c) :
    D C (fun t => Maps M (a t) (b t) (c t)) := by
  unfold Maps Exact; fo

theorem drawD {F : Γ → M.obj → M.obj} (u : V C a)
    (v : V C.up (fun t => F t.1 t.2)) : V C (fun t => draw M (a t) (F t)) := by
  have e : V C.up.up.up (fun t => F t.1.1.1 t.2) := by
    apply V.pull (B:=C.up.up.up) (r:=fun t => (t.1.1.1,t.2)) v
    intro f h
    rcases h with rfl|⟨g,hg,rfl⟩
    · exact .inl rfl
    exact .inr ⟨_,.inr ⟨_,.inr ⟨_,hg,rfl⟩,rfl⟩,rfl⟩
  apply V.pick (r:=fun t => Exact M (a t) (F t)) (V.const _)
  unfold Exact; fo; exact e

theorem partD {P : Γ → M.obj → Prop} (u : V C a)
    (v : D C.up (fun t => P t.1 t.2)) : V C (fun t => Chart.part M (a t) (P t)) := by
  have e : D C.up.up (fun t => P t.1.1 t.2) := by
    apply D.pull (B:=C.up.up) (r:=fun t => (t.1.1,t.2)) v
    intro f h
    rcases h with rfl|⟨g,hg,rfl⟩
    · exact .inl rfl
    exact .inr ⟨_,.inr ⟨_,hg,rfl⟩,rfl⟩
  apply V.pick (r:=fun t r => ∀ z, M.mem z r ↔ M.mem z (a t) ∧ P t z) (V.const _)
  apply D.all
  exact ((V.last _).mem (V.last _).up).iff (((V.last _).mem u.up.up).and e)

def clip (M : Model.{u}) (X g : M.obj) := draw M X (read M g)

theorem clipD (u : V C a) (v : V C b) :
    V C (fun t => clip M (a t) (b t)) :=
  drawD (F:=fun t => read M (b t)) u (v.up.rd (V.last _))

theorem clip_get (g : M.obj) (h : M.mem x X) : read M (clip M X g) x = read M g x :=
  (draw_spec X ((V.const g).rd (V.root M))).get h

theorem Maps.clip (e : Maps M X A f) (h : M.sub Y X) :
    Maps M Y A (TreeGame.clip M Y f) :=
  (draw_spec Y ((V.const f).rd (V.root M))).maps fun x l => e.2 _ (h x l)

theorem down (n : N M) : M.sub n.v M.omega := by
  apply D.ind (r:=fun i => M.sub i.v M.omega) _ (fun x h => (M.empty_spec x h).elim) _ n
  · unfold Sets.sub; fo
  intro i ih x h
  obtain ⟨y,e,t⟩ := (M.union_spec _ _).mp h
  rcases (M.pair_spec _ _ _).mp e with rfl|rfl
  · exact ih x t
  have q : x = i.v := ((M.pair_spec _ _ _).mp t).elim id id
  exact q.symm ▸ i.ok

theorem sub_of_le (l : n ≤ m) : M.sub n.v m.v :=
  fun x h => tll (a:=⟨x,down n x h⟩) h l

theorem Maps.extN (hf : Maps M n.v A f) (hg : Maps M n.v B g)
    (eq : ∀ i : N M, i < n → read M f i.v = read M g i.v) : f = g :=
  hf.ext hg fun x h => eq ⟨x,down n x h⟩ h

theorem Maps.extOmega (hf : Maps M M.omega A f) (hg : Maps M M.omega B g)
    (eq : ∀ i : N M, read M f i.v = read M g i.v) : f = g :=
  hf.ext hg fun x h => eq ⟨x,h⟩

end IU8111DC.TreeGame
