import IU881TapeGridCode
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}
open IU821FO (cylD)
open IU821FO (agreeCyl unword unword_cyl)
variable {objs : N M → M.obj} {meas : M.obj → M.obj}

def cutVal (M : Model.{u}) (X : M.obj) := embed (asNN M X)
theorem cutValV (p : V A f) : SV A (fun i => cutVal M (f i)) :=
  (asNN_V p).ord (V.const _)
theorem cutVal_nonnegative (X : M.obj) : 0 ≤ cutVal M X := embed_nonneg _
theorem cv_raw (p : inUnit M X) : (cutVal M X).pos.v = X := by
  let y : NN M := ⟨X,p.1,qOne M,p.2⟩
  exact congrArg NN.v (asNN_v y)
theorem cv_le (p : inUnit M X) (q : inUnit M Y) :
    cutVal M X ≤ cutVal M Y ↔ M.sub X Y := by
  rw [← from_order (cutVal_nonnegative _) (cutVal_nonnegative _),cv_raw p,cv_raw q]
theorem cv_zero (M : Model.{u}) : cutVal M M.empty = 0 := congrArg embed (asNN_v (0 : NN M))
theorem cv_one (M : Model.{u}) : cutVal M (CutOne M) = 1 := congrArg embed (asNN_v (1 : NN M))
theorem cv_unit (p : inUnit M X) : cutVal M X ≤ 1 := by
  rw [← cv_one]; exact (cv_le p ⟨cutOne_mem M,subId _⟩).mpr p.2
theorem cv_add (p : inUnit M X) (q : inUnit M Y) :
    cutVal M (CutAdd M X Y) = cutVal M X + cutVal M Y := by
  let x : NN M := ⟨X,p.1,qOne M,p.2⟩
  let y : NN M := ⟨Y,q.1,qOne M,q.2⟩
  change embed (asNN M (x+y).v) = embed (asNN M x.v) + embed (asNN M y.v)
  rw [asNN_v,asNN_v,asNN_v,embed_add]
theorem cv_mul (p : inUnit M X) (q : inUnit M Y) :
    cutVal M (CutMul M X Y) = cutVal M X * cutVal M Y := by
  let x : NN M := ⟨X,p.1,qOne M,p.2⟩
  let y : NN M := ⟨Y,q.1,qOne M,q.2⟩
  change embed (asNN M (x*y).v) = embed (asNN M x.v) * embed (asNN M y.v)
  rw [asNN_v,asNN_v,asNN_v,embed_mul]

structure BoundedAdd (M : Model.{u}) (L : M.obj → M.obj) : Prop where
  law : FiniteAdd M L
  bound : ∀ {X}, M.mem X (ActualBorel M) → M.sub (L X) (CutOne M)

theorem BoundedAdd.unit (p : BoundedAdd M meas) (e : M.mem X (ActualBorel M)) :
    inUnit M (meas X) := ⟨p.law.value e,p.bound e⟩

theorem integral_add (p : UnitRail M P) (h : NativeFair M μ) :
    BoundedAdd M (railIntegral P μ) := by
  have l := prob_finite_cut h.1
  exact ⟨rail_finite p l,fun e => subChain (rail_dom p l e) (l.2.2.1 _ e)⟩

def ObjBank (J : N M → M.obj) :=
  ∀ ⦃Γ : Type u⦄ ⦃A : Ctx M Γ⦄ ⦃i : Γ → N M⦄, Num A i → V A (fun t => J (i t))

def rangeSet (n : N M) (J : N M → M.obj) :=
  cut M (IU882.C M) fun x => ∃ i, i < n ∧ M.mem x (J i)
theorem rangeV (d : ObjBank objs) (p : Num A i) : V A (fun t => rangeSet (i t) objs) := by
  apply vcut (V.const _); apply D.exN
  let j := Num.norm (V.last A.up)
  exact (j.lt p.up.up).and ((V.last A).up.mem (d j))
theorem range_spec (d : ObjBank objs) (n : N M) (x : M.obj) :
    M.mem x (rangeSet n objs) ↔ M.mem x (IU882.C M) ∧ ∃ i, i < n ∧ M.mem x (objs i) := by
  apply mem_cut
  apply D.exN
  let j := Num.norm (V.last (base M))
  exact (j.lt (Num.const _)).and ((V.root M).up.mem (d j))

theorem range_start (d : ObjBank objs) : rangeSet 0 objs = M.empty := by
  apply M.ext; intro x; rw [range_spec d]
  exact iff_of_false (fun ⟨_,i,h,_⟩ => lt0 i h) (M.empty_spec _)

theorem range_next (d : ObjBank objs) (n : N M) (z : M.sub (objs n) (IU882.C M)) :
    rangeSet (S n) objs = TapeUnion M (rangeSet n objs) (objs n) := by
  apply M.ext; intro x; rw [range_spec d,tapeUnion_spec,range_spec d]
  constructor
  · rintro ⟨v,i,g,b⟩
    rcases ltS.mp g with rfl|h
    · exact .inr b
    exact .inl ⟨v,i,h,b⟩
  rintro (⟨v,i,g,b⟩|b)
  · exact ⟨v,i,trans g (next _),b⟩
  exact ⟨z _ b,n,next _,b⟩

theorem bank_result (l : BoundedAdd M meas) (d : ObjBank objs) (n : N M)
    (p : ∀ i, i < n → M.mem (objs i) (ActualBorel M))
    (s : ∀ i j, i < j → j < n → ∀ x, ¬ (M.mem x (objs i) ∧ M.mem x (objs j))) :
    M.mem (rangeSet n objs) (ActualBorel M) ∧
    csum n (fun i => inc (cutVal M (meas (objs i)))) = inc (cutVal M (meas (rangeSet n objs))) := by
  have g : Coded (fun i => inc (cutVal M (meas (objs i)))) :=
    fun _ _ _ u => (cutValV (l.law.code (d u))).inc
  apply D.ind (r:=fun k => k ≤ n → M.mem (rangeSet k objs) (ActualBorel M) ∧
    csum k (fun i => inc (cutVal M (meas (objs i)))) = inc (cutVal M (meas (rangeSet k objs))))
    _ _ _ n (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp (((rangeV d i).mem (V.const _)).and
      ((g.sum i).eq (cutValV (l.law.code (rangeV d i))).inc))
  · intro _
    rw [range_start d,sum_zero g,l.law.start,cv_zero]
    exact ⟨borel_empty _,rfl⟩
  intro i ih v
  have b := Sle.mp v
  obtain ⟨w,h⟩ := ih (.inr b)
  have e := p i b
  have z : ∀ x, ¬(M.mem x (rangeSet i objs) ∧ M.mem x (objs i)) := by
    rintro x ⟨a,t⟩
    obtain ⟨_,j,u,q⟩ := (range_spec d _ _).mp a
    exact s _ _ u b _ ⟨q,t⟩
  rw [range_next d _ ((M.power_spec _ _).mp ((actualBorel_sigma M).1 _ e)),sum_step g,h,l.law.add w e z,cv_add (l.unit w) (l.unit e),inc_add]
  exact ⟨borel_union_two w e,rfl⟩
end IU881.Freeze.Block.Fourier
