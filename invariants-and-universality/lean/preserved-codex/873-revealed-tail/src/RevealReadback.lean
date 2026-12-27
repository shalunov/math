import RevealDecode
/-! The readback tape is an internal real, uniformly definable in the
observation and the number supplied by the index graph. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IURevealed
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4200000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {x y z : Γ → Real M} {f g : Γ → M.obj}
variable {P G B : M.obj} {C : Real M} {m d r : N M}

def recover (P : M.obj) (d : N M) (y : Real M) (a : N M) :=
  tape fun j => look (decode P d y a (S j)) j

theorem recoverV (P : M.obj) (d : N M) (v : RV A y) (a : Num A i) :
    RV A fun t => recover P d (y t) (i t) := by
  let j := Num.norm (V.last A)
  exact FnV.tape (t:=fun t j => look (decode P d (y t) (i t) (S j)) j)
    ((decodeD _ _ v.up a.up j.s).look j)

theorem recovered (hd : 0 < d) (h : Predictor P m r d) {x y : Real M} {i : N M}
    (e : Eventually P r d x y i) : recover P d y (encode P r d x y i) = x := by
  let a := encode P r d x y i
  let j := Num.norm (V.root M)
  have g : Inside (fun j => look (decode P d y a (S j)) j) :=
    graph_exists ((decodeD _ _ (RV.const _) (Num.const _) j.s).look j)
  apply Real.by_bit
  intro t
  have l : t < depth r d (plus (cutoff P r d x y i) (S t)) :=
    tll (next _) (ll (leQ _ _) (depth_ge r hd _))
  rw [recover,g.bit_tape]
  unfold a
  rw [decode_prefix h e,priorWord,Cyl,look_tab (bitIn _) l,bit_bool]

theorem injective_index (hd : 0 < d) (h : Predictor P m r d)
    {x z y : Real M} {i j : N M} (u : Eventually P r d x y i) (v : Eventually P r d z y j)
    (e : encode P r d x y i = encode P r d z y j) : x = z ∧ i = j := by
  have l := recovered hd h u
  rw [e,recovered hd h v] at l
  exact ⟨l.symm,(cp_inj e).1⟩

def pairSpace (M : Model.{u}) (X Y : M.obj) :=
  M.power (M.power (M.sUnion (M.pair X Y)))
theorem inPair {X Y a b : M.obj} (ha : M.mem a X) (hb : M.mem b Y) :
    M.mem (M.ordered a b) (pairSpace M X Y) :=
  pair_bound ((M.union_spec _ _).mpr ⟨X,(M.pair_spec _ _ _).mpr (.inl rfl),ha⟩)
    ((M.union_spec _ _).mpr ⟨Y,(M.pair_spec _ _ _).mpr (.inr rfl),hb⟩)
def markSpace (M : Model.{u}) := pairSpace M (M.power M.omega) M.omega
theorem mark_in (x : Real M) (i : N M) : M.mem (mark x i) (markSpace M) :=
  inPair ((M.power_spec _ _).mpr x.sub) i.ok
theorem mark_inj {x z : Real M} {i j : N M} (h : mark x i = mark z j) :
    x = z ∧ i = j :=
  ⟨Real.ext (op_inj (M:=M) h).1,N.ext (op_inj (M:=M) h).2⟩

/-- Only the attained keys will be retained for the actual decoder. -/
def Attained (G B P : M.obj) (r d : N M) (y : Real M) (a : N M) :=
  ∃ x i, OnCore B x i ∧ Rel G x y ∧ a = encode P r d x y i

theorem attainedD (G B P : M.obj) (r d : N M) (u : RV A y) (v : Num A i) :
    D A fun t => Attained G B P r d (y t) (i t) := by
  apply D.exR; apply D.exN
  let z := (RV.view (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact ((z.v.ord j.v).mem (V.const _)).and ((relD (V.const _) z u.up.up).and
    (v.up.up.eq (encodeD _ _ _ z u.up.up j)))

/-- A general separation lemma for a partial map from marked tapes.
The right side characterizes all entries, including the domain. -/
def GraphOn (R : M.obj) (Q : Real M → N M → Prop) (F : Real M → N M → M.obj) :=
  ∀ p, M.mem p R ↔ ∃ y a, Q y a ∧ p = M.ordered (mark y a) (F y a)
theorem graph_on (Y : M.obj) {Q : Real M → N M → Prop} {F : Real M → N M → M.obj}
    (q : ∀ {Γ : Type u} {A : Ctx M Γ} {y a}, RV A y → Num A a → D A fun t => Q (y t) (a t))
    (v : ∀ {Γ : Type u} {A : Ctx M Γ} {y a}, RV A y → Num A a → V A fun t => F (y t) (a t))
    (b : ∀ y a, Q y a → M.mem (F y a) Y) : ∃ R, GraphOn R Q F := by
  let T := fun p => ∃ y a, Q y a ∧ p = M.ordered (mark y a) (F y a)
  have t : D (base M) T := by
    apply D.exR; apply D.exN
    let y := (RV.view (V.last (base M))).up
    let a := Num.norm (V.last (base M).up)
    exact (q y a).and ((V.root M).up.up.eq ((y.v.ord a.v).ord (v y a)))
  obtain ⟨R,h⟩ := sep (pairSpace M (markSpace M) Y) t
  refine ⟨R,fun p => (h p).trans ⟨And.right,fun l => ⟨?_,l⟩⟩⟩
  obtain ⟨y,a,e,rfl⟩ := l
  exact inPair (mark_in _ _) (b _ _ e)

theorem GraphOn.atKey {R : M.obj} {Q : Real M → N M → Prop}
    {F : Real M → N M → M.obj} (h : GraphOn R Q F) (y : Real M) (a : N M) (w : M.obj) :
    M.mem (M.ordered (mark y a) w) R ↔ Q y a ∧ w = F y a := by
  rw [h]
  constructor
  · rintro ⟨z,i,v,l⟩
    obtain ⟨r,t⟩ := op_inj (M:=M) l
    obtain ⟨rfl,rfl⟩ := mark_inj r
    exact ⟨v,t⟩
  rintro ⟨u,rfl⟩
  exact ⟨_,_,u,rfl⟩

theorem GraphOn.lookup {R : M.obj} {Q : Real M → N M → Prop}
    {F : Real M → N M → M.obj} (h : GraphOn R Q F) {y : Real M} {a : N M} (u : Q y a) :
    read M R (mark y a) = F y a :=
  pick_spec (p:=M.atPair R (mark y a)) ((h.atKey _ _ _).mpr ⟨u,rfl⟩)
    (fun _ l => ((h.atKey _ _ _).mp l).2)
end IURevealed
