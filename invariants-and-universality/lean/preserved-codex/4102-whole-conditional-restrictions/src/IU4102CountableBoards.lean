import IU311InternalOpenCoding
import IU4101ADBridge
import IU4103Internal

open IU16410 IU823FO IU4101ADRecoding IU311Internal Classical
noncomputable section
namespace IU4102.Native
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instCountableMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

theorem inPoolCode {P x : Γ → M.obj} (dp : V A P) (dx : V A x) :
    IU823FO.D A (fun t => InPool M (P t) (x t)) := by
  apply IU823FO.D.exN
  apply IU823FO.D.ex
  let k := (Num.norm (V.last A)).up
  let y := V.last A.up
  exact (y.mem (V.const _)).and (((dp.up.up.rd k.v).rd y).eq dx.up.up)

theorem boardInjectsCode {a x : Γ → M.obj} (da : V A a) (dx : V A x) :
    IU823FO.D A (fun t => Injects M (a t) (x t)) := by
  apply IU823FO.D.all
  apply IU823FO.D.all
  let i := (V.last A).up
  let j := V.last A.up
  exact (i.mem da.up.up).imp ((j.mem da.up.up).imp
    (((dx.up.up.rd i).eq (dx.up.up.rd j)).imp (i.eq j)))

theorem rawGoodSectionsCode {G P : Γ → M.obj} (dg : V A G) (dp : V A P) :
    IU823FO.D A (fun t => RawGoodSections M M.omega (G t) (P t)) := by
  apply IU823FO.D.all
  apply IU823FO.D.all
  let a := (V.last A).up
  let x := V.last A.up
  apply IU823FO.D.imp (dSmall a)
  apply IU823FO.D.imp (dSub a (V.const _))
  apply IU823FO.D.imp (dArray a x)
  apply IU823FO.D.imp
  · apply IU823FO.D.all
    let i := V.last A.up.up
    exact (i.mem a.up).imp (inPoolCode dp.up.up.up (x.up.rd i))
  apply IU823FO.D.imp (boardInjectsCode a x)
  apply IU823FO.D.allN
  let j := Num.norm (V.last A.up.up)
  let b := vFiniteComplement (d:=M.omega) a.up
  let tail := vTail (V.const M.omega) a.up b x.up (dg.up.up.up.rd j.v)
  exact (dOpen b (V.const M.empty) tail).and (dDense b (V.const M.empty) tail)

/-- Membership of a test on literal boards suffices for every tail
section. Off the board space the two test objects may differ. -/
theorem goodSectionsOfBoardRows {G R P : M.obj}
    (tests : Tests M M.omega M.empty G)
    (refine' : ∀ y, ArrayOn M M.omega y → ∀ j : N M,
      M.mem y (read M R j.v) → M.mem y (read M G j.v))
    (good : RawGoodSections M M.omega R P) : RawGoodSections M M.omega G P := by
  intro a x small sub ax pool inj j
  have split := complement_splits sub
  refine ⟨tail_open split ax (tests.2 j).1,?_⟩
  intro y hy b sb bd n
  obtain ⟨z,hz,near,hit⟩ := (good _ _ small sub ax pool inj j).2 y hy b sb bd n
  exact ⟨z,hz,near,(tail_iff hz.1 _ _ _ _).mpr
    (refine' _ (split.fits ax hz.1).1 j ((tail_iff hz.1 _ _ _ _).mp hit))⟩

def BoardChoice (f : M.obj) (Q : N M → M.obj → Prop) (i : N M) (B : Real M) : Prop :=
  let R := DecodedTests M M.omega f B
  Tests M M.omega M.empty R ∧ ∀ P, RawGoodSections M M.omega R P → Q i P

theorem boardChoiceCode (f : M.obj) (Q : N M → M.obj → Prop)
    (code : ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {P : Γ → M.obj},
      Num A i → V A P → IU823FO.D A (fun t => Q (i t) (P t))) :
    IU821FO.ChoiceDef M (BoardChoice f Q) := by
  intro Γ A i B hi hB
  let R := vDecodedTests (V.const M.omega) (V.const f) hB
  apply IU823FO.D.and (dTests (V.const M.omega) (V.const M.empty) R)
  apply IU823FO.D.all
  exact (rawGoodSectionsCode R.up (V.last A)).imp (code hi.up (V.last A))

/-- One countable board bank for an internally definable sequence of
requirements. Internal choice is applied only to real codes of open
banks, before the common pool is constructed. -/
theorem countableBoards (ad : IU4102.AD M.omega) (Q : N M → M.obj → Prop)
    (code : ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {P : Γ → M.obj},
      Num A i → V A P → IU823FO.D A (fun t => Q (i t) (P t)))
    (each : ∀ i : N M, ∃ G, Tests M M.omega M.empty G ∧
      ∀ P, RawGoodSections M M.omega G P → Q i P) :
    ∃ T, Tests M M.omega M.empty T ∧ ∀ P, RawGoodSections M M.omega T P →
      ∀ i : N M, Q i P := by
  obtain ⟨f,_,read'⟩ := map_exists M.omega (V.root M)
  have id' (i : M.obj) (hi : M.mem i M.omega) : read M f i = i := read' _ hi
  have fi : Injects M M.omega f := fun i j hi hj eq =>
    (id' i hi).symm.trans (eq.trans (id' j hj))
  have fn' (i : M.obj) (hi : M.mem i M.omega) : M.mem (read M f i) M.omega :=
    (id' i hi).symm ▸ hi
  have avail (i : N M) : ∃ B : Real M, BoardChoice f Q i B := by
    obtain ⟨G,tg,force⟩ := each i
    obtain ⟨B,tests,rows⟩ := encode_internal_open_tests fi fn' tg
    exact ⟨B,tests,fun P good =>
      force P (goodSectionsOfBoardRows tg (fun y hy j => (rows y hy j).mp) good)⟩
  obtain ⟨S,chosen⟩ := IU821FO.real_choice (IU4101ADBridge.paired_AD_of_literal M ad)
    (boardChoiceCode f Q code) avail
  let bank := fun i : N M => DecodedTests M M.omega f (IU821FO.entry M S i)
  let k := Num.norm (V.root M)
  have defn : V (base M) (fun x => read M (bank (lo (asN M x))) (hi (asN M x)).v) :=
    (vDecodedTests (V.const M.omega) (V.const f)
      (IU821FO.entryD (V.const S) k.lo)).rd k.hi.v
  obtain ⟨T,g,get⟩ := map_exists M.omega defn
  have at' (m : N M) : read M T m.v = read M (bank (lo m)) (hi m).v := by
    have r := get _ m.ok
    rwa [asN_v] at r
  refine ⟨T,⟨g,?_⟩,?_⟩
  · intro m
    rw [at']
    exact (chosen (lo m)).1.2 (hi m)
  intro P sections i
  apply (chosen i).2 P
  intro a x small sub ax pool inj j
  have h := sections _ _ small sub ax pool inj (cp i j)
  rw [at',lo_cp,hi_cp] at h
  exact h


/-- The index set itself may be any internal set admitting an injection
into the original omega. Unused indices receive the full board space. -/
theorem countableBoardsOn (ad : IU4102.AD M.omega) {a : M.obj}
    (count : IU4102.emb (IU4102.el a) (IU4102.el M.omega)) (Q : M.obj → M.obj → Prop)
    (code : ∀ {Γ : Type u} {A : Ctx M Γ} {i P : Γ → M.obj},
      V A i → V A P → IU823FO.D A (fun t => Q (i t) (P t)))
    (each : ∀ i, M.mem i a → ∃ G, Tests M M.omega M.empty G ∧
      ∀ P, RawGoodSections M M.omega G P → Q i P) :
    ∃ T, Tests M M.omega M.empty T ∧ ∀ P, RawGoodSections M M.omega T P →
      ∀ i, M.mem i a → Q i P := by
  obtain ⟨f,gf,inj⟩ := count
  let R := fun n : N M => fun P => ∀ i, IU4102.val f i n.v → Q i P
  have defn : ∀ {Γ : Type u} {A : Ctx M Γ} {n : Γ → N M} {P : Γ → M.obj},
      Num A n → V A P → IU823FO.D A (fun t => R (n t) (P t)) := by
    intro Γ A n P hn hp
    apply IU823FO.D.all
    exact (((V.last A).ord hn.up.v).mem (V.const f) |>.congr
      (fun _ => (val_iff _ _ _).symm)).imp (code (V.last A) hp.up)
  have avail (n : N M) : ∃ G, Tests M M.omega M.empty G ∧
      ∀ P, RawGoodSections M M.omega G P → R n P := by
    by_cases ran : ∃ i, IU4102.val f i n.v
    · obtain ⟨i,fi⟩ := ran
      obtain ⟨G,tg,ok⟩ := each i (IU4103.typed gf fi).1
      exact ⟨G,tg,fun P good j fj => inj _ _ _ fi fj ▸ ok P good⟩
    obtain ⟨G,g,rd⟩ := map_exists M.omega (V.const (Boards M M.omega))
    refine ⟨G,⟨g,?_⟩,fun _ _ i fi => (ran ⟨i,fi⟩).elim⟩
    intro j
    rw [rd _ j.ok]
    exact ⟨boards_open _,boards_dense _⟩
  obtain ⟨T,tests,all⟩ := countableBoards ad R defn avail
  refine ⟨T,tests,?_⟩
  intro P good i ia
  obtain ⟨n,fi⟩ := IU4103.total gf ia
  exact all P good ⟨n,(IU4103.typed gf fi).2⟩ i fi

#print axioms rawGoodSectionsCode
#print axioms goodSectionsOfBoardRows
#print axioms boardChoiceCode
#print axioms countableBoards
#print axioms countableBoardsOn
end IU4102.Native
