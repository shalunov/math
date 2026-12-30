import RR.ModelStatement
import J821Thin
import YuDCNative
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
open Classical Computes RR.Internal
set_option maxHeartbeats 3400000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {o a b c d f : Fn M}
variable {x y z r m U V W : Real M} {i j k n t s w : N M}

/-- One native oracle program enumerates all levels of a single internal open code. -/
def UniformOpen (y U : Real M) :=
  ∃ h : Fn M, Computes (bit y) h ∧ Enumerates h U

/-- A decidable prefix presentation. Padding an arbitrary enumeration to
the trial length gives this form, proved in Presentation. -/
def EffectivelyClosed (y : Real M) (K : Real M → Prop) :=
  ∃ U : Real M, TLe U y ∧ ∀ x, K x ↔ ¬OpenAt U 0 x

def LexLE (x y : Real M) :=
  ∀ i, Agree x y i → bit x i = 1 → bit y i = 1

def RandomMinimum (y m : Real M) :=
  MartinLof y m ∧ ∃ K, EffectivelyClosed y K ∧ K m ∧ ∀ z, K z → LexLE m z

def CommonRandom (y v : Real M) :=
  ∃ r, MartinLof y r ∧ TLe r (jump y) ∧ TLe r v

def NonBase (y v : Real M) :=
  ∃ d, TLe d (jump y) ∧ TLe d v ∧ ¬ ∃ z, MartinLof (join y d) z ∧ TLe d (join y z)

/-- Null difference means an open cover at every internal precision. -/
def TwoTests (y v m : Real M) :=
  ∃ V W, UniformOpen v V ∧ UniformOpen (jump y) W ∧ Budget W ∧
    ∀ n, OpenAt V n m ∧ ∀ k, Thin (fun r => OpenAt V n r ∧ ¬OpenAt W n r) k

def At (F : Real M → M.obj) (P : Real M → Real M → Prop) (y : Real M) :=
  ∃ v, F y = degree v ∧ P y v

def Cofinal (P : Real M → Prop) := ∀ b, ∃ y, TLe b y ∧ P y

theorem uniform_of_le (d : TLe U y) : UniformOpen y U :=
  ⟨_,emitAllPC d,registers U⟩

theorem bit_cases (r : Real M) (i : N M) : bit r i = 0 ∨ bit r i = 1 := by
  unfold bit
  split <;> simp

/-- The path construction of internal compactness, with the zero preference
retained as a lexicographic certificate at every internal position. -/
theorem least_closed (h : ∃ r, ¬OpenAt U 0 r) :
    ∃ m, ¬OpenAt U 0 m ∧ ∀ z, ¬OpenAt U 0 z → LexLE m z := by
  let B : Real M := ⟨M.omega,fun _ p => p⟩
  have all (a : Real M) : stage B 0 0 a :=
    ⟨Cyl a 0,by rw [Cyl,lo_tab]; exact refl _,(cp 0 (Cyl a 0)).ok,own _ _⟩
  let w := iter (cp 0 0) (advance B U 0)
  have sd := @advanceStep _ B U 0
  have d : Inside w := graph_exists (Num.iter (s:=fun _ => advance B U 0) (Num.const _)
    (Num.norm (IU823FO.V.root M)) (sd (Num.norm (IU823FO.V.last (base M))).up (Num.norm (IU823FO.V.last _))))
  have g (i : N M) : GapAt B U 0 i (w i) := by
    apply D.ind (r:=fun j => GapAt B U 0 j (w j)) _ _ _ i
    · let l := Num.norm (IU823FO.V.root M)
      exact gapD B U 0 l ((FnV.fixed d).call l)
    · obtain ⟨r,hr⟩ := h
      exact fun n => ⟨r,((level_zero _).mp ⟨r,rfl⟩).trans (iter_zero _ sd).symm,
        all r,fun v => hr (stage_open _ v)⟩
    · intro j t
      rw [show w (S j) = advance B U 0 j (w j) from iter_succ _ sd _]
      exact propagate t
  let t := fun i => nextBit B U 0 i (w i)
  have ht : Inside t := graph_exists (nextD B U 0 (Num.norm (IU823FO.V.root M))
    ((FnV.fixed d).call (Num.norm (IU823FO.V.root M))))
  let r := tape t
  have eq (i : N M) : Cyl r i = w i := by
    apply D.ind (r:=fun j => Cyl r j = w j) _ _ _ i
    · let l := Num.norm (IU823FO.V.root M)
      exact (cylD (RV.const r) l).eq ((FnV.fixed d).call l)
    · exact ((level_zero _).mp ⟨r,rfl⟩).trans (iter_zero _ sd).symm
    · intro j q
      change Cyl (tape t) (S j) = _
      rw [cyl_extend,ht.bit_tape,show w (S j) = advance B U 0 j (w j) from iter_succ _ sd _]
      change extend (Cyl r j) (bool (t j)) = extend (w j) (t j)
      rw [q]
      unfold t nextBit
      split <;> simp
  refine ⟨r,?_,?_⟩
  · intro p
    obtain ⟨n,v⟩ := (covered U r 0).mp p
    obtain ⟨b,pb,_,hb⟩ := g n n
    have a : Agree r b n := agreeCyl (by rw [eq,← pb]; exact own _ _)
    exact hb (stageL U 0 n r b a v)
  intro z hz i a p
  rcases bit_cases z i with b|b
  · have u : GapAt B U 0 (S i) (extend (w i) 0) := by
      intro n
      refine ⟨z,?_,all z,fun v => hz (stage_open _ v)⟩
      rw [cyl_extend,← cyl_eq a,b,eq]
    change bit (tape t) i = 1 at p
    rw [ht.bit_tape] at p
    simp only [t,nextBit,ite_eq_left u] at p
    exact (nz (by simpa using p.symm)).elim
  exact b

theorem exists_randomMinimum (y : Real M) : ∃ m, RandomMinimum y m := by
  obtain ⟨W,g,_,_,_,_,_,_,_,_,_,h,d⟩ := relative_universal_recurrence y
  obtain ⟨m,p,q⟩ := least_closed h
  exact ⟨m,(d m p).1,(fun x => ¬OpenAt W 0 x),⟨W,g,fun _ => Iff.rfl⟩,p,q⟩

end FirstJump.Minima.Internal
