import IU823Interpret
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

/-! All indices, tuples and choice records below are objects of M.
We use IU823FO.read, never the uninterpreted symbol M.app. -/

def On (M : Model.{u}) (d f : M.obj) : Prop :=
  ∀ t, M.mem t f ↔ ∃ i, M.mem i d ∧ t = M.ordered i (read M f i)

def Injects (M : Model.{u}) (d f : M.obj) : Prop :=
  ∀ i j, M.mem i d → M.mem j d → read M f i = read M f j → i = j

def Small (M : Model.{u}) (a : M.obj) : Prop :=
  ∃ n : N M, ∃ f, On M a f ∧ Injects M a f ∧ ∀ x, M.mem x a → M.mem (read M f x) n.v

def Cantor (M : Model.{u}) := M.power M.omega
def blank (M : Model.{u}) := M.singleton M.omega
def plusSet (M : Model.{u}) (a b : M.obj) := M.sUnion (M.pair a b)
def Letters (M : Model.{u}) := plusSet M (Cantor M) (M.singleton (blank M))

def Pad (M : Model.{u}) (p : M.obj) : Prop :=
  On M M.omega p ∧ ∀ i, M.mem i M.omega → M.mem (read M p i) (Letters M)
def Ranges (M : Model.{u}) (p S : M.obj) : Prop :=
  ∀ x, M.mem x S ↔ M.mem x (Cantor M) ∧ ∃ i : N M, read M p i.v = x

def Xh (M : Model.{u}) (s : M.obj) : Prop := ∃ p, Pad M p ∧ Ranges M p s

def X (M : Model.{u}) (s : M.obj) : Prop :=
  Xh M s ∧ ∃ g, On M M.omega g ∧ Injects M M.omega g ∧
    ∀ i, M.mem i M.omega → M.mem (read M g i) s

theorem real_iff (M : Model.{u}) (x : M.obj) :
    M.mem x (Cantor M) ↔ ∃ r : Real M, x = r.v := by
  exact ⟨fun h => ⟨⟨x,(M.power_spec _ _).mp h⟩, rfl⟩, by
    rintro ⟨r,rfl⟩
    exact (M.power_spec _ _).mpr r.sub⟩

theorem no_self (M : Model.{u}) (a : M.obj) : ¬ M.mem a a := by
  intro h
  obtain ⟨b,hb,he⟩ := M.foundation (M.singleton a)
    (fun e => M.empty_spec a (e ▸ (M.pair_spec a a a).mpr (.inl rfl)))
  obtain rfl : b = a := ((M.pair_spec _ _ _).mp hb).elim id id
  exact he _ h hb

theorem blank_invalid (M : Model.{u}) : ¬ M.mem (blank M) (Cantor M) :=
  fun h => no_self M _ ((M.power_spec _ _).mp h _ ((M.pair_spec _ _ _).mpr (.inl rfl)))

theorem plus_mem (M : Model.{u}) (a b x : M.obj) :
    M.mem x (plusSet M a b) ↔ M.mem x a ∨ M.mem x b := by
  simp only [plusSet, M.union_spec, M.pair_spec]
  constructor
  · rintro ⟨u,h|h,hx⟩
    · exact Or.inl (h ▸ hx)
    · exact Or.inr (h ▸ hx)
  · rintro (hx|hx)
    · exact ⟨a,.inl rfl,hx⟩
    · exact ⟨b,.inr rfl,hx⟩

theorem letter_iff (M : Model.{u}) (x : M.obj) :
    M.mem x (Letters M) ↔ M.mem x (Cantor M) ∨ x = blank M := by
  simp only [Letters, plus_mem, Sets.singleton, M.pair_spec, or_self]

theorem Xh.sub {s : M.obj} (h : Xh M s) : M.sub s (Cantor M) := by
  obtain ⟨p,_,hp⟩ := h
  exact fun x hx => ((hp x).mp hx).1

theorem map_exists {f : M.obj → M.obj} (d : M.obj) (hf : V (base M) f) :
    ∃ g, On M d g ∧ ∀ i, M.mem i d → read M g i = f i := by
  obtain ⟨g,hg⟩ := IU823FO.replace d ((V.root M).ord hf)
  have he (i) (hi : M.mem i d) : read M g i = f i := by
    apply pick_spec
    · exact (hg _).mpr ⟨i,hi,rfl⟩
    · intro y hy
      obtain ⟨z,_,hz⟩ := (hg _).mp hy
      obtain ⟨rfl,r⟩ := op_inj hz
      exact r
  refine ⟨g,fun t => (hg t).trans ?_,he⟩
  exact exists_congr fun i => and_congr_right fun hi => by rw [he i hi]

theorem On.ext {d f g : M.obj} (hf : On M d f) (hg : On M d g)
    (h : ∀ i, M.mem i d → read M f i = read M g i) : f = g :=
  M.ext _ _ fun t => (hf t).trans (Iff.trans
    (exists_congr fun i => and_congr_right fun hi => by rw [h i hi]) (hg t).symm)

theorem ranges_exist (M : Model.{u}) (p : M.obj) : ∃ s, Ranges M p s :=
  sep (Cantor M) (p := fun x => ∃ i : N M, read M p i.v = x) (by fo)

def rangeOf (M : Model.{u}) (p : M.obj) := pick M.empty (Ranges M p)
theorem ranges_spec (M : Model.{u}) (p : M.obj) : Ranges M p (rangeOf M p) := by
  obtain ⟨s,hs⟩ := ranges_exist M p
  have e : rangeOf M p = s := pick_spec hs (fun _ h => M.ext _ _ fun x =>
    (h x).trans (hs x).symm)
  exact e.symm ▸ hs

theorem empty_Xh (M : Model.{u}) : Xh M M.empty := by
  obtain ⟨p,hp,he⟩ := map_exists M.omega (V.const (blank M))
  refine ⟨p,⟨hp,fun i hi => (letter_iff _ _).mpr (.inr (he i hi))⟩,fun x => ?_⟩
  constructor
  · exact fun h => (M.empty_spec _ h).elim
  · rintro ⟨hx,i,rfl⟩
    exact (blank_invalid M (he i.v i.ok ▸ hx)).elim

def cut (M : Model.{u}) (a : M.obj) (p : M.obj → Prop) :=
  pick M.empty fun b => ∀ x, M.mem x b ↔ M.mem x a ∧ p x

theorem mem_cut (a : M.obj) {p : M.obj → Prop} (d : D (base M) p) (x : M.obj) :
    M.mem x (cut M a p) ↔ M.mem x a ∧ p x := by
  obtain ⟨b,h⟩ := sep a d
  have e : cut M a p = b :=
    pick_spec h (fun _ k => M.ext _ _ fun y => (k y).trans (h y).symm)
  rw [e,h]

variable {Γ : Type u} {A : Ctx M Γ} {a b c : Γ → M.obj}

theorem vCut {p : Γ → M.obj → Prop} (ha : V A a)
    (d : D A.up (fun t => p t.1 t.2)) :
    V A (fun s => cut M (a s) (p s)) := by
  unfold cut
  apply V.pick (V.const _)
  apply D.all
  apply D.iff ((V.last _).mem (V.last _).up)
  apply D.and ((V.last _).mem ha.up.up)
  apply D.pull (B := A.up.up) (r := fun t => (t.1.1,t.2)) d
  intro f hf
  rcases hf with rfl | ⟨v,hv,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_,.inr ⟨v,hv,rfl⟩,rfl⟩

theorem vPower (ha : V A a) : V A (fun s => M.power (a s)) := by
  apply V.spec (r := fun s t => ∀ x, M.mem x t ↔ M.sub x (a s))
  · unfold Sets.sub
    fo
  · intro s t
    exact ⟨fun h => M.ext _ _ fun x => (h x).trans (M.power_spec _ _).symm,
      by rintro rfl; exact M.power_spec _⟩

theorem dOn (ha : V A a) (hb : V A b) : D A (fun s => On M (a s) (b s)) := by
  unfold On
  fo
theorem dInj (ha : V A a) (hb : V A b) : D A (fun s => Injects M (a s) (b s)) := by
  unfold Injects
  fo
theorem dSmall (ha : V A a) : D A (fun s => Small M (a s)) := by
  unfold Small
  repeat' first | with_reducible apply dOn | with_reducible apply dInj | fo1
theorem dPad (ha : V A a) : D A (fun s => Pad M (a s)) := by
  unfold Pad
  repeat' first | with_reducible apply dOn | fo1
theorem dRange (ha : V A a) (hb : V A b) :
    D A (fun s => Ranges M (a s) (b s)) := by
  unfold Ranges
  fo
theorem dXh (ha : V A a) : D A (fun s => Xh M (a s)) := by
  unfold Xh
  repeat' first | with_reducible apply dPad | with_reducible apply dRange | fo1
theorem dX (ha : V A a) : D A (fun s => X M (a s)) := by
  unfold X
  repeat' first | with_reducible apply dXh | with_reducible apply dOn |
    with_reducible apply dInj | fo1

theorem dSub (ha : V A a) (hb : V A b) : D A (fun s => M.sub (a s) (b s)) := by
  unfold Sets.sub
  fo

syntax "step311" : tactic
macro_rules
  | `(tactic| step311) => `(tactic| first
    | with_reducible apply dOn | with_reducible apply dInj | with_reducible apply dSmall
    | with_reducible apply dPad | with_reducible apply dRange | with_reducible apply dXh
    | with_reducible apply dX | with_reducible apply dSub | with_reducible apply vPower
    | with_reducible apply vCut | fo2)
macro "obj311" : tactic => `(tactic| repeat' step311)

def GraphBound (M : Model.{u}) (d r : M.obj) :=
  M.power (M.power (M.power (plusSet M d r)))

theorem graph_bound {d r f : M.obj} (hf : On M d f)
    (hv : ∀ i, M.mem i d → M.mem (read M f i) r) : M.mem f (GraphBound M d r) := by
  apply (M.power_spec _ _).mpr
  intro t ht
  obtain ⟨i,hi,rfl⟩ := (hf t).mp ht
  apply (M.power_spec _ _).mpr
  intro a ha
  have h₁ := (plus_mem M d r i).mpr (.inl hi)
  have h₂ := (plus_mem M d r _).mpr (.inr (hv i hi))
  rcases (M.pair_spec _ _ _).mp ha with rfl | rfl <;>
    apply (M.power_spec _ _).mpr <;> intro y hy <;>
    rcases (M.pair_spec _ _ _).mp hy with rfl | rfl <;> assumption

def Pads (M : Model.{u}) := cut M (GraphBound M M.omega (Letters M)) (Pad M)
theorem mem_pads (M : Model.{u}) (p : M.obj) : M.mem p (Pads M) ↔ Pad M p := by
  rw [Pads, mem_cut _ (dPad (V.root M))]
  exact ⟨And.right, fun h => ⟨graph_bound h.1 h.2,h⟩⟩

def SetsH (M : Model.{u}) := cut M (M.power (Cantor M)) (Xh M)
theorem mem_setsH (M : Model.{u}) (s : M.obj) : M.mem s (SetsH M) ↔ Xh M s := by
  rw [SetsH, mem_cut _ (dXh (V.root M))]
  exact ⟨And.right, fun h => ⟨(M.power_spec _ _).mpr h.sub,h⟩⟩

end IU311Internal
