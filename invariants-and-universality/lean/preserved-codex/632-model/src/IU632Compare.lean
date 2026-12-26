import IU632Row
import IU632LiftRelation

/-! Compare two ordered pairs of quotient entries in the model's own game.
The four coordinates are decoded on disjoint progressions. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

def evenR (x : Real M) := tape (fun i => bit x (ev i))
def oddR (x : Real M) := tape (fun i => bit x (S (ev i)))

theorem rv_even {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} (h : RV A x) :
    RV A (fun a => evenR (x a)) :=
  FnV.tape (h.up.bit.call ((Num.norm (V.last _)).add (Num.norm (V.last _))))

theorem bit_even (x : Real M) (i) : bit (evenR x) i = bit x (ev i) := by
  have d : Inside (fun i => bit x (ev i)) := by
    rw [← (bitIn x).graph.fun_eq]
    apply graph_exists
    unfold ev
    fd
  rw [evenR,d.bit_tape,bit_bool]

theorem even_join (x y : Real M) : evenR (IU823FO.join x y) = x :=
  Real.by_bit fun i => (bit_even _ _).trans (join_spec x y i).1

theorem rv_odd {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} (h : RV A x) :
    RV A (fun a => oddR (x a)) :=
  FnV.tape (h.up.bit.call ((Num.norm (V.last _)).add (Num.norm (V.last _))).s)

theorem bit_odd (x : Real M) (i) : bit (oddR x) i = bit x (S (ev i)) := by
  have d : Inside (fun i => bit x (S (ev i))) := by
    rw [← (bitIn x).graph.fun_eq]
    apply graph_exists
    unfold ev
    fd
  rw [oddR,d.bit_tape,bit_bool]

theorem odd_join (x y : Real M) : oddR (IU823FO.join x y) = y :=
  Real.by_bit fun i => (bit_odd _ _).trans (join_spec x y i).2

def RowTest (M : Model.{u}) (T : M.obj → M.obj → M.obj → M.obj → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → M.obj},
    V A a → V A b → V A c → V A d → D A (fun t => T (a t) (b t) (c t) (d t))

variable {T : M.obj → M.obj → M.obj → M.obj → Prop}

def compareRows (T : M.obj → M.obj → M.obj → M.obj → Prop) (x : Real M) :=
  T (cls (evenR (evenR x))) (cls (oddR (evenR x))) (cls (evenR (oddR x))) (cls (oddR (oddR x)))

theorem compare_four (x y z t : Real M) :
    compareRows T (four x y z t) ↔ T (cls x) (cls y) (cls z) (cls t) := by
  simp only [compareRows,four,even_join,odd_join]

theorem compare_e0 {x y : Real M} (h : E0 x y) :
    compareRows T x ↔ compareRows T y := by
  have half {a b : Real M} (u : E0 a b) : E0 (evenR a) (evenR b) ∧ E0 (oddR a) (oddR b) := by
    obtain ⟨n,v⟩ := u
    refine ⟨⟨n,fun i hi => ?_⟩,⟨n,fun i hi => ?_⟩⟩
    · rw [bit_even,bit_even]; exact v _ (ll hi (leP _ _))
    · rw [bit_odd,bit_odd]; exact v _ (ll (ll hi (leP _ _)) (.inr (next _)))
  obtain ⟨k,l⟩ := half h
  obtain ⟨i,j⟩ := half k
  obtain ⟨m,n⟩ := half l
  rw [compareRows,compareRows,(cls_eq _ _).mpr i,(cls_eq _ _).mpr j,
    (cls_eq _ _).mpr m,(cls_eq _ _).mpr n]

theorem d_compare (h : RowTest M T) {Γ : Type u} {A : Ctx M Γ} {p q : Γ → Fn M}
    (hp : FnV A p) (hq : FnV A q) :
    D A (fun a => compareRows T (input (p a) (q a))) := by
  have w := (hp.stream hq).tape
  exact h (v_cls (rv_even (rv_even w))) (v_cls (rv_odd (rv_even w)))
    (v_cls (rv_even (rv_odd w))) (v_cls (rv_odd (rv_odd w)))

theorem compare_game (h : RowTest M T) :
    ∃ W, (∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z) ∧
      ∀ p q : Fn M, Inside p → Inside q →
        ((∃ z, pairPlay p q z ∧ M.mem z W) ↔ compareRows T (input p q)) := by
  let B := M.power (M.power (M.power M.omega))
  let wins := fun z => ∃ f g, z = M.ordered f g ∧ Graph (val M f) f ∧ Graph (val M g) g ∧
    compareRows T (input (val M f) (val M g))
  have d : D (base M) wins := by
    unfold wins
    repeat' first | with_reducible apply d_compare h | fo3
  obtain ⟨W,e⟩ := sep (M.power (M.power B)) d
  refine ⟨W,fun z hz => ?_,fun p q hp hq => ⟨?_,?_⟩⟩
  · obtain ⟨f,g,eq,u,v,_⟩ := ((e _).mp hz).2
    exact ⟨_,_,f,g,u,v,eq⟩
  · rintro ⟨z,⟨u,v,hp,hq,rfl⟩,hz⟩
    obtain ⟨f,g,eq,hf,hg,b⟩ := ((e _).mp hz).2
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) eq
    rwa [hp.fun_eq,hq.fun_eq] at b
  · intro b
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    refine ⟨_,⟨_,_,hf,hg,rfl⟩,(e _).mpr ⟨?_,f,g,rfl,by rwa [hf.fun_eq],
      by rwa [hg.fun_eq],by rwa [hf.fun_eq,hg.fun_eq]⟩⟩
    apply (M.power_spec _ _).mpr
    intro x hx
    have fB : M.mem f B := graph_bound hf
    have gB : M.mem g B := graph_bound hg
    rcases (M.pair_spec _ _ _).mp hx with rfl|rfl <;>
      apply (M.power_spec _ _).mpr <;> intro y hy <;>
      rcases (M.pair_spec _ _ _).mp hy with rfl|rfl <;> assumption

end InvariantsUniversality.Chapter6.InternalJ
