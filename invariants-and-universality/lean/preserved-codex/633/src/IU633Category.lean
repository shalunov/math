import IU633Rows
open IU16410 IU823FO Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {G H' Q K A e : M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

theorem both (d : DenseCode M G) (h : DenseCode M H') :
    ∃ B, DenseCode M B ∧ ∀ x : Real M, passes B x → passes G x ∧ passes H' x := by
  let P (a : M.obj) :=
    let i := asN M a
    (lo (lo i) = 0 ∧ Hit G (hi (lo i)) (hi i)) ∨
    (lo (lo i) ≠ 0 ∧ Hit H' (hi (lo i)) (hi i))
  obtain ⟨B,hb⟩ := sep (M:=M) M.omega (p:=P) (by unfold P Hit; fw)
  have t (n w : N M) : Hit B n w ↔
      (lo n = 0 ∧ Hit G (hi n) w) ∨ (lo n ≠ 0 ∧ Hit H' (hi n) w) := by
    unfold Hit
    rw [hb,and_iff_right (cp n w).ok]
    simp only [P,Hit,asN_v,lo_cp,hi_cp]
  refine ⟨B,⟨fun _ hx => ((hb _).mp hx).1,?_⟩,?_⟩
  · intro n w hw
    by_cases c : lo n = 0
    · obtain ⟨u,a,b,k⟩ := d.2 (hi n) w hw
      exact ⟨u,a,b,fun v hv l => (t _ _).mpr (.inl ⟨c,k v hv l⟩)⟩
    · obtain ⟨u,a,b,k⟩ := h.2 (hi n) w hw
      exact ⟨u,a,b,fun v hv l => (t _ _).mpr (.inr ⟨c,k v hv l⟩)⟩
  · intro x hx
    constructor
    · intro n
      obtain ⟨k,u⟩ := hx (cp 0 n)
      exact ⟨k,by simpa only [t,lo_cp,hi_cp,ne_eq,not_true_eq_false,false_and,or_false,
        true_and] using u⟩
    · intro n
      obtain ⟨k,u⟩ := hx (cp 1 n)
      exact ⟨k,by simpa [t,nz] using u⟩

def Large (M : Model.{u}) (P : M.obj → Prop) :=
  ∃ G, DenseCode M G ∧ ∀ x : Real M, passes G x → P (cls x)

/-- The square category law proved by TailGame.squareAD on invariant tests, with both orders of sections. -/
def Square (M : Model.{u}) (Q : M.obj) :=
  ∀ B, M.sub B (cart M Q Q) → ∃ b : Prop,
    Large M (fun x => Large M (fun y => M.mem (M.ordered x y) B ↔ b)) ∧
    Large M (fun x => Large M (fun y => M.mem (M.ordered y x) B ↔ b))

theorem common {P R : M.obj → Prop} (u : Large M P) (v : Large M R) :
    ∃ G, DenseCode M G ∧ ∀ x : Real M, passes G x → P (cls x) ∧ R (cls x) := by
  obtain ⟨g,hg,p⟩ := u
  obtain ⟨h,hh,q⟩ := v
  obtain ⟨t,d,k⟩ := both hg hh
  exact ⟨t,d,fun x hx => ⟨p x (k x hx).1,q x (k x hx).2⟩⟩

def zero (M : Model.{u}) : Real M := ⟨M.empty, fun _ h => (M.empty_spec _ h).elim⟩

theorem ordered_slice (hq : QuotSet M Q) (hk : (model M).ordinal K)
    (sq : Square M Q) (e : M.obj) :
    ∃ G w, DenseCode M G ∧ ∀ x : Real M, passes G x →
      (model M).vec e M.empty (1 : N M).v
        ((model M).index K M.empty (1 : N M).v) (cls x) w := by
  let m := model M
  let I := m.index K M.empty (1 : N M).v
  have least : m.least I m.order := m.index_least hk (next (0 : N M))
  obtain ⟨g,law,exist⟩ := m.joint Q K e M.empty (1 : N M).v
  let F := read M g
  have good {x} (hx : M.mem x Q) : m.vec e M.empty (1 : N M).v I x (F x) := by
    obtain ⟨v,hv,u⟩ := exist x hx
    have eq : F x = v := pick_spec (p:=M.atPair g x) hv u
    rw [eq]
    obtain ⟨a,b,he,_,k⟩ := (law _).mp hv
    obtain ⟨rfl,rfl⟩ := m.inj he
    exact k
  have sub {x} (hx : M.mem x Q) : m.sub (F x) I :=
    fun i hi => (((good hx) i).mp hi).1
  obtain ⟨C,_,hc⟩ := m.comparisons I
  let P (z) := ∃ x y, z = M.ordered x y ∧ M.mem (M.ordered (F x) (F y)) C
  obtain ⟨B,hb⟩ := sep (M:=M) (cart M Q Q) (p:=P) (by unfold P F; fo)
  have test {x y} (hx : M.mem x Q) (hy : M.mem y Q) :
      M.mem (M.ordered x y) B ↔ m.before m.order (F x) (F y) := by
    rw [hb,← hc _ _ (sub hx) (sub hy)]
    constructor
    · rintro ⟨_,a,b,he,h⟩
      obtain ⟨rfl,rfl⟩ := op_inj (M:=M) he
      exact h
    · exact fun h => ⟨(cart_spec (M:=M) _ _ _).mpr ⟨_,_,rfl,hx,hy⟩,x,y,rfl,h⟩
  obtain ⟨b,u,v⟩ := sq B (fun _ h => ((hb _).mp h).1)
  obtain ⟨D,d,k⟩ := common u v
  let x := cls (send D (zero M))
  have hx : M.mem x Q := (hq x).mpr ⟨_,rfl⟩
  have r := k _ (pass d (zero M))
  obtain ⟨G,t,s⟩ := common r.1 r.2
  refine ⟨G,F x,t,?_⟩
  intro y hy
  have hq' := (hq (cls y)).mpr ⟨y,rfl⟩
  have a := (test hx hq').symm.trans (s y hy).1
  have c := (test hq' hx).symm.trans (s y hy).2
  have n : ¬ b := fun h => m.before_asym least (sub hx) (sub hq') (a.mpr h) (c.mpr h)
  have eq := m.compare_vec least (m.lex_asym m.asym (m.lex_asym m.asym m.asym))
    (sub hx) (sub hq')
  rw [eq.resolve_right (fun h => n (h.elim a.mp c.mp))]
  exact good hq'

theorem slice (hq : (model M).quotient M.omega M.empty (1 : N M).v Q)
    (hk : (model M).ordinal K) (sq : Square M Q)
    (ha : (model M).full (cart M Q K) A) :
    ∃ e L p w, Rows M Q K A e L p w := by
  obtain ⟨u,e,he,_⟩ := ha
  obtain ⟨G,w,d,hw⟩ := ordered_slice ((quotient_iff (M:=M) Q).mp hq) hk sq e
  obtain ⟨L,_,hl,_,_,im,k⟩ := one_row d hq
  refine ⟨e,L,cls (send G (zero M)),w,(quotient_iff (M:=M) Q).mp hq,hk,u,he,hl,
    (im _).mpr ⟨_,rfl⟩,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := k x hx
  exact hw y hy

end IU633FO
