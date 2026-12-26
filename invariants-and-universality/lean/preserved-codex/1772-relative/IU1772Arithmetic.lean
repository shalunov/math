import IU1772Sequences
/-! Initial ordinals and cofinality in a transitive set. Comparisons quantify over its own set-coded functions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet
variable {M : ZFSet.{u}} (P : InternalForcing M)


variable {N : ZFSet.{u}} {A : Type (u+1)} {c : Env N A} {x y : A → ZFSet.{u}} (U : Space N)

def OrdinalSet (L : ZFSet.{u}) := (∀ a ∈ L, ∀ b ∈ a, b ∈ L) ∧
  (∀ a ∈ L, ∀ b ∈ a, ∀ d ∈ b, d ∈ a) ∧
  ∀ a ∈ L, ∀ b ∈ L, a ∈ b ∨ a = b ∨ b ∈ a

def Initial (N r : ZFSet.{u}) := OrdinalSet r ∧ ∀ s ∈ r, ¬ ∃ f ∈ N, Injects r s f

def Next (N r s : ZFSet.{u}) := r ∈ s ∧ Initial N s ∧ ∀ t ∈ s, ¬ (r ∈ t ∧ Initial N t)

def Cof (N r d : ZFSet.{u}) := OrdinalSet d ∧ (∃ f ∈ N, Cofinal d r f) ∧
  ∀ s ∈ d, ¬ ∃ f ∈ N, Cofinal s r f

def Regular (N r : ZFSet.{u}) := Initial N r ∧ Cof N r r

variable {L t : ZFSet.{u}}

theorem OrdinalSet.sub (h : OrdinalSet L) (ht : t ∈ L) : OrdinalSet t :=
  ⟨h.2.1 t ht,fun a ha => h.2.1 a (h.1 _ ht _ ha),fun a ha b hb =>
    h.2.2 a (h.1 _ ht _ ha) b (h.1 _ ht _ hb)⟩

theorem OrdinalSet.least (h : OrdinalSet L) {d : ZFSet.{u} → Prop} (ne : ∃ a ∈ L, d a) :
    ∃! a, a ∈ L ∧ d a ∧ ∀ b ∈ a, ¬ d b := by
  have step (a : ZFSet.{u}) (ha : a ∈ L) (da : d a) : ∃ b ∈ L, d b ∧ ∀ z ∈ b, ¬ d z := by
    induction a using ZFSet.inductionOn with
    | _ a ih =>
      by_cases e : ∃ b ∈ a, d b
      · obtain ⟨b,hb,db⟩ := e
        exact ih b hb (h.1 _ ha _ hb) db
      · exact ⟨a,ha,da,fun b hb db => e ⟨b,hb,db⟩⟩
  obtain ⟨a,ha,da⟩ := ne
  obtain ⟨b,hb,db,k⟩ := step a ha da
  refine ⟨b,⟨hb,db,k⟩,?_⟩
  rintro z ⟨hz,dz,m⟩
  rcases h.2.2 z hz b hb with e|e|e
  · exact (k _ e dz).elim
  · exact e
  · exact (m _ e db).elim

include U in
def Test.ordinal (hx : Slot c x) : Test c (fun w => OrdinalSet (x w)) :=
  (Test.every U hx (Test.every U Slot.new (Test.mem Slot.new hx.up.up))).and
    ((Test.every U hx (Test.every U Slot.new
      (Test.every U Slot.new (Test.mem Slot.new Slot.new.up.up)))).and
    (Test.every U hx (Test.every U hx.up ((Test.mem Slot.new.up Slot.new).or
      ((Test.eq Slot.new.up Slot.new).or (Test.mem Slot.new Slot.new.up))))))

include U in
def Test.initial (hx : Slot c x) : Test c (fun w => Initial N (x w)) :=
  (Test.ordinal U hx).and (Test.every U hx
    (Test.ex (Test.inj U hx.up.up Slot.new.up Slot.new)).not)

include U in
def Test.next (hx : Slot c x) (hy : Slot c y) : Test c (fun w => Next N (x w) (y w)) :=
  (Test.mem hx hy).and ((Test.initial U hy).and (Test.every U hy
    ((Test.mem hx.up Slot.new).and (Test.initial U Slot.new)).not))

include U in
def Test.cofinality (hx : Slot c x) (hy : Slot c y) : Test c (fun w => Cof N (x w) (y w)) :=
  (Test.ordinal U hy).and ((Test.ex (Test.cof U hy.up hx.up Slot.new)).and
    (Test.every U hy (Test.ex (Test.cof U Slot.new.up hx.up.up Slot.new)).not))

include U in
def Test.regular (hx : Slot c x) : Test c (fun w => Regular N (x w)) :=
  (Test.initial U hx).and (Test.cofinality U hx hx)

theorem Cof.unique {r d e : ZFSet.{u}} (hd : Cof N r d) (he : Cof N r e) (h : OrdinalSet L)
    (dL : d ∈ L) (eL : e ∈ L) : d = e := by
  rcases h.2.2 d dL e eL with lt|eq|gt
  · exact (he.2.2 _ lt hd.2.1).elim
  · exact eq
  · exact (hd.2.2 _ gt he.2.1).elim

include U in
theorem Space.diagonal {r : ZFSet.{u}} (hr : r ∈ N) : ∃ f ∈ N, Cofinal r r f := by
  have hv : Params N (fun _ => r) := fun _ => hr
  obtain ⟨f,hf,h⟩ := select U (U.prod hr hr) hv
    (Test.someIn U (parameter hv 0) (Test.pairIs U Slot.new Slot.new input.up))
  have diag (a : ZFSet.{u}) (ha : a ∈ r) : pair a a ∈ f :=
    (h _).mpr ⟨pair_mem_prod.mpr ⟨ha,ha⟩,a,ha,rfl⟩
  refine ⟨f,hf,⟨fun z hz => ((h z).mp hz).1,fun a ha => ⟨a,diag a ha,?_⟩⟩,
    fun a ha => ⟨a,ha,a,ha,diag a ha,.inl rfl⟩⟩
  intro b hb
  obtain ⟨_,t,_,e⟩ := (h _).mp hb
  have eq : pair a b = pair t t := e
  exact (pair_inj.mp eq).2.trans (pair_inj.mp eq).1.symm

include U in
theorem Space.cofinality {r : ZFSet.{u}} (hr : r ∈ N) (ho : OrdinalSet r) :
    ∃ d ∈ N, (d = r ∨ d ∈ r) ∧ Cof N r d := by
  by_cases h : ∃ d ∈ r, ∃ f ∈ N, Cofinal d r f
  · obtain ⟨d,⟨hd,e,k⟩,_⟩ := ho.least h
    exact ⟨d,U.down hr hd,.inr hd,ho.sub hd,e,k⟩
  · exact ⟨r,hr,.inl rfl,ho,U.diagonal hr,fun d hd e => h ⟨d,hd,e⟩⟩

def Unbounded (N L : ZFSet.{u}) := ∀ a ∈ L, ∃ b ∈ L, a ∈ b ∧ Initial N b

theorem Unbounded.successor (ub : Unbounded N L) (h : OrdinalSet L) (ht : t ∈ L) :
    ∃! y, y ∈ L ∧ Next N t y := by
  obtain ⟨y,⟨hy,⟨ty,iy⟩,k⟩,uniq⟩ := h.least (ub _ ht)
  refine ⟨y,⟨hy,ty,iy,k⟩,?_⟩
  rintro z ⟨hz,tz,iz,m⟩
  exact uniq z ⟨hz,⟨tz,iz⟩,m⟩

end MixedBV.Ground.Relative
end
