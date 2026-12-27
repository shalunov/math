import IU225Pullback
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

def Active (M : Model.{u}) (H : M.obj) (q : N M) (s : M.obj) :=
  M.mem (M.ordered q.v s) H
def Seen (A B : ListCode M) (a b : M.obj) (q : N M) (s : M.obj) :=
  ∃ y, InRow B q y ∧ roots A a (get b y) = s
def Pattern (A B : ListCode M) (H : M.obj) (q : N M) (a b : M.obj) :=
  ∀ s, Active M H q s ↔ Seen A B a b q s

structure Heads (A B : ListCode M) (F H : M.obj) : Prop where
  range : ∀ q s, Active M H q s → Has B.dom q
  bound : ∀ q, Has B.dom q → ∃ n, ∀ s, Active M H q s → ∀ i, Has s i → i < n
  positive : ∀ q, ¬ Active M H q M.empty
  typical : ∀ q, Has B.dom q → Full (Observe A B F (Pattern A B H q))

/-- Define the entire table by separation on pairs. There is no choice
of a sequence of typical samples, finite enumerations or output tuples. -/
theorem heads (input : SingleMap M) (f : Arrow A B F) (p : Pushes A B F) :
    ∃ H, Heads A B F H := by
  let Q := fun q s => Full (Observe A B F (fun a b => Seen A B a b q s))
  let P := fun z => ∃ (q : N M) (s : M.obj), z = M.ordered q.v s ∧ Has B.dom q ∧ Q q s
  obtain ⟨H,u⟩ := sep (pairSpace M M.omega (M.power M.omega)) (p:=P) (by
    unfold P Has Q Full Observe Image Seen InRow
    repeat' first | with_reducible apply rootsV | with_reducible apply rowsD
                  | with_reducible apply orbitV | with_reducible apply drawD
                  | with_reducible apply budgetD | with_reducible apply coversD | wstep)
  have right (q s) (hs : Active M H q s) : Has B.dom q ∧ Q q s := by
    obtain ⟨j,t,e,hj,g⟩ := ((u _).mp hs).2
    obtain ⟨l,rfl⟩ := op_inj (M:=M) e
    have eq : q = j := by simpa only [asN_v] using congrArg (asN M) l
    rw [eq]; exact ⟨hj,g⟩
  have rowData (q) (hq : Has B.dom q) :
      (∃ n, ∀ s, Active M H q s → ∀ i, Has s i → i < n) ∧
      ¬ Active M H q M.empty ∧ Full (Observe A B F (Pattern A B H q)) := by
    obtain ⟨R,r,v⟩ := relation f hq
    obtain ⟨S,Z,n,small,k⟩ := input A R r
    have eq (s) : Active M H q s ↔ M.mem s S := by
      constructor
      · intro hs
        obtain ⟨t,kt,l⟩ := inhabit (meet k (right _ _ hs).2)
        obtain ⟨a,ha⟩ := draw_exists A t
        obtain ⟨b,hb⟩ := image_exists f ha
        obtain ⟨y,hy,e⟩ := l _ ha _ hb
        exact ((kt a ha).1 s).mpr ⟨_,(v _ ha.1 ha.rows _ hb _).mpr ⟨y,hy,rfl⟩,e⟩
      intro hs
      obtain ⟨t,kt⟩ := inhabit k
      obtain ⟨a,ha⟩ := draw_exists A t
      obtain ⟨d,_,e⟩ := ((kt _ ha).1 s).mp hs
      apply (u _).mpr
      refine ⟨pairMem q.ok ((M.power_spec _ _).mpr (e ▸ roots_sub A a d)),
        q,s,rfl,hq,?_⟩
      apply k.mono
      intro t' kt' a' ha' b' hb'
      obtain ⟨d',md,ed⟩ := ((kt' a' ha').1 s).mp hs
      obtain ⟨y,hy,rfl⟩ := (v _ ha'.1 ha'.rows _ hb' _).mp md
      exact ⟨_,hy,ed⟩
    refine ⟨⟨n,fun s hs => small _ ((eq s).mp hs)⟩,?_,?_⟩
    · intro hs
      obtain ⟨t,kt⟩ := inhabit k
      obtain ⟨a,ha⟩ := draw_exists A t
      obtain ⟨b,hb⟩ := image_exists f ha
      obtain ⟨d,md,ed⟩ := ((kt a ha).1 _).mp ((eq _).mp hs)
      have old := ((kt a ha).2 d).mpr ⟨md,ed⟩
      obtain ⟨y,hy,rfl⟩ := (v _ ha.1 ha.rows _ hb _).mp md
      obtain ⟨c,hc⟩ := hb.1 y hy.1
      obtain ⟨t',kt',g⟩ := inhabit (meet k (forbid p q c))
      obtain ⟨a',ha'⟩ := draw_exists A t'
      obtain ⟨b',hb'⟩ := image_exists f ha'
      have l := (((kt' a' ha').2 _).mp old).1
      obtain ⟨z,hz,w⟩ := (v _ ha'.1 ha'.rows _ hb' _).mp l
      exact g _ ha' _ hb' z hz (w.trans hc)
    apply k.mono
    intro t kt a ha b hb s
    rw [eq,(kt _ ha).1]
    constructor
    · rintro ⟨d,md,ed⟩
      obtain ⟨y,hy,rfl⟩ := (v _ ha.1 ha.rows _ hb _).mp md
      exact ⟨y,hy,ed⟩
    · rintro ⟨y,hy,ed⟩
      exact ⟨_,(v _ ha.1 ha.rows _ hb _).mpr ⟨y,hy,rfl⟩,ed⟩
  exact ⟨H,fun q s h => (right q s h).1,fun q hq => (rowData q hq).1,
    fun q e => (rowData q (right _ _ e).1).2.1 e,fun q hq => (rowData q hq).2.2⟩

end IU225.Necessity
