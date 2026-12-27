import IU4101PhysicalConeAction

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101SubtreeWordSwap IU4102.Native Classical
noncomputable section
namespace IU4101FreeSlotAction
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 70000000
set_option maxRecDepth 16000

def transposeAt (z : M.obj) (x y : N M) (i : M.obj) (k : N M) :=
  if i = z then flipDigit x y k else k

theorem transpose_code (z : M.obj) (x y : N M) {i : Γ → M.obj} {k : Γ → N M}
    (di : V A i) (dk : Num A k) :
    Num A (fun t => transposeAt z x y (i t) (k t)) :=
  Num.cond (di.eq (V.const z)) (flip_code (Num.const x) (Num.const y) dk) dk

theorem transpose_involution (z : M.obj) (x y : N M) (i : M.obj) (k : N M) :
    transposeAt z x y i (transposeAt z x y i k) = k := by
  by_cases h : i = z
  · simp [transposeAt,h,IU4101SubtreeWordSwap.flip_flip]
  · simp [transposeAt,h]

def unaddressed (a L z : M.obj) :=
  ¬ ∃ t n, M.mem t a ∧ IU4102.rel L t n z

def transposeRow (z : M.obj) (x y : N M) (i : M.obj) :=
  graphSet M.omega (fun j => (transposeAt z x y i (asN M j)).v)

def transposeBank (a z : M.obj) (x y : N M) :=
  graphSet a (transposeRow z x y)

theorem actual_free_transpose {a L W z : M.obj} (hz : unaddressed a L z) (x y : N M) :
    TreeAction M.omega a L W (transposeBank a z x y) ∧
    ∀ i, M.mem i a → ∀ k l : N M, IU4102.rel (transposeBank a z x y) i k.v l.v ↔ transposeAt z x y i k = l := by
  have row (i : M.obj) : SlotPermutation M.omega (transposeRow z x y i) ∧
      ∀ k l : N M, IU4102.val (transposeRow z x y i) k.v l.v ↔ transposeAt z x y i k = l := by
    obtain ⟨g,ev⟩ := built_graph M.omega (P:=IU4102.el M.omega)
      (transpose_code z x y (V.const i) (Num.norm (V.root M))).v
      (fun j _ => (transposeAt z x y i (asN M j)).ok)
    have r (k l : N M) : IU4102.val (transposeRow z x y i) k.v l.v ↔ transposeAt z x y i k = l := by
      rw [transposeRow,ev,asN_v,and_iff_right k.ok]
      exact ⟨fun e => N.ext e.symm,fun e => congrArg N.v e.symm⟩
    refine ⟨⟨g,?_,?_⟩,r⟩
    · intro a b c ac bc
      let k : N M := ⟨a,(IU4103.typed g ac).1⟩
      let l : N M := ⟨b,(IU4103.typed g bc).1⟩
      let j : N M := ⟨c,(IU4103.typed g ac).2⟩
      have e := congrArg (transposeAt z x y i) (((r k j).mp ac).trans ((r l j).mp bc).symm)
      rw [transpose_involution,transpose_involution] at e
      exact congrArg N.v e
    · intro k kw
      let a : N M := ⟨k,kw⟩
      exact ⟨_,(r (transposeAt z x y i a) a).mpr (transpose_involution z x y i a)⟩
  obtain ⟨g,ev⟩ := built_graph a
    (graphSet_code (V.const _) (transpose_code z x y (V.root M).up
      (Num.norm (V.last (base M)))).v) (fun i _ => (row i).1)
  let U := transposeBank a z x y
  let sb : SlotBank M.omega a U := ⟨g⟩
  have readU (i : M.obj) (ia : M.mem i a) (k l : N M) :
      IU4102.rel U i k.v l.v ↔ transposeAt z x y i k = l := by
    constructor
    · rintro ⟨f,fi,kl⟩
      have e : f = transposeRow z x y i := ((ev i f).mp fi).2
      rw [e] at kl
      exact ((row i).2 _ _).mp kl
    · intro e
      exact ⟨_,(ev _ _).mpr ⟨ia,rfl⟩,((row i).2 _ _).mpr e⟩
  refine ⟨⟨sb,?_⟩,readU⟩
  intro i j k l m n kl mn
  obtain ⟨ia,kw,lw⟩ := sb.types kl
  obtain ⟨ja,mw,nw⟩ := sb.types mn
  let kk : N M := ⟨k,kw⟩
  let ll : N M := ⟨l,lw⟩
  let mm : N M := ⟨m,mw⟩
  let nn : N M := ⟨n,nw⟩
  have fwd {q r : M.obj} (p : PhysicalParent M.omega a L W i q j r) : i ≠ z ∧ j ≠ z := by
    obtain ⟨d,e,_,_,_,_,⟨t,ta,_,_,_,di,ej⟩,_,_,_,_,_⟩ := p
    exact ⟨fun eq => hz ⟨t,d,ta,eq ▸ di⟩,fun eq => hz ⟨t,e,ta,eq ▸ ej⟩⟩
  have ends (p : i ≠ z ∧ j ≠ z) : k = l ∧ m = n := by
    have a₁ := (readU i ia kk ll).mp kl
    have a₂ := (readU j ja mm nn).mp mn
    rw [transposeAt,ite_eq_right p.1] at a₁
    rw [transposeAt,ite_eq_right p.2] at a₂
    exact ⟨congrArg N.v a₁,congrArg N.v a₂⟩
  exact ⟨fun p => by obtain ⟨e,f⟩ := ends (fwd p); rwa [←e,←f],
    fun p => by obtain ⟨e,f⟩ := ends (fwd p); rwa [e,f]⟩

end IU4101FreeSlotAction
