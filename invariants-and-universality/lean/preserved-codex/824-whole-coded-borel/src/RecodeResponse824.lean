import RecodeTable824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
noncomputable section
namespace Brief824.Degree.ConeMachine
universe u
variable {M : Model.{u}} (h : ZF M.toSets)
variable {Γ : Type u} {A : Ctx M Γ} {a : Γ → Real M} {i : Γ → N M} {s : Γ → M.obj}
variable {H K W E T r f : M.obj} {side : Bool}

variable {x y b : Real M} {n m : N M}

def saysOne (H T : M.obj) (side : Bool) (b x : Real M) (n : N M) :=
  ∃ t, M.mem t H ∧ wordLength (M:=M) t (playerIndex side n) ∧
    Agree (mergePlay side x b) (streamReal M t) (playerIndex side n) ∧ M.atPair T t M.one

def placed (H T : M.obj) (side : Bool) (b x : Real M) (n : N M) :=
  ∀ i, i < n → (bit x i = 1 ↔ saysOne H T side b x i)

theorem mergePlayD (side : Bool) (b : Real M) (z : RV A a) :
    RV A (fun t => mergePlay side (a t) b) := by
  cases side
  · exact (RV.const b).join z
  · exact z.join (RV.const b)

theorem saysOneD (H T : M.obj) (side : Bool) (b : Real M) (z : RV A a) (k : Num A i) :
    D A (fun t => saysOne H T side b (a t) (i t)) := by
  apply D.ex
  let v := V.last A
  let l := positionD side k.up
  exact (v.mem (V.const H)).and ((wordLengthD v l).and
    ((agreeD (mergePlayD side b z.up) (streamRealD v) l).and
      ((v.ord (V.const M.one)).mem (V.const T))))

theorem placedD (H T : M.obj) (side : Bool) (b : Real M) (z : RV A a) (k : Num A i) :
    D A (fun t => placed H T side b (a t) (i t)) := by
  apply D.allN
  let n := Num.norm (V.last A)
  exact (n.lt k.up).imp (((bitD z.up n).eq (Num.const 1)).iff (saysOneD H T side b z.up n))

theorem merge_agree (side : Bool) (b : Real M) (g : Agree x y n) :
    Agree (mergePlay side x b) (mergePlay side y b) (playerIndex side n) := by
  intro i l
  obtain ⟨j,rfl|rfl⟩ := index_cases side i
  · have p : j < n := by
      have t := playerIndex_mono side (le_of_lt l)
      exact t.resolve_left (fun e => ir _ (e ▸ l))
    rw [merge_own,merge_own,g j p]
  · rw [merge_other,merge_other]

theorem saysOne_agree (H T : M.obj) (side : Bool) (b : Real M) (e : Agree x y n) :
    saysOne H T side b x n ↔ saysOne H T side b y n := by
  have u := merge_agree side b e
  refine exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  exact ⟨fun d i l => (u i l).symm.trans (d i l),fun d i l => (u i l).trans (d i l)⟩

theorem placed_agree (d : placed H T side b x n) (l : m ≤ n) (e : Agree x y m) :
    placed H T side b y m := by
  intro i v
  rw [← e i v]
  exact (d i (tll v l)).trans (saysOne_agree H T side b fun _ z => e _ (IU823FO.trans z v))

theorem placed_unique (d : placed H T side b x n) (u : placed H T side b y m)
    (l : n ≤ m) : Agree x y n := by
  refine D.ind (r:=fun i => i ≤ n → Agree x y i) ?_ ?_ ?_ _ (IU823FO.refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp (agreeD (RV.const _) (RV.const _) i)
  · exact fun _ i v => False.elim (lt0 i v)
  intro i ih a j v
  have g := ih (le_of_lt (Sle.mp a))
  rcases ltS.mp v with rfl|t
  · exact bitEq ((d _ (Sle.mp a)).trans ((saysOne_agree _ _ _ _ g).trans
      (u _ (tll (Sle.mp a) l)).symm))
  exact g j t

theorem realBy (P : N M → Prop) (d : D (base M) (fun z => P (asN M z))) :
    ∃ x : Real M, ∀ i, bit x i = 1 ↔ P i := by
  obtain ⟨Y,v⟩ := sep M.omega d
  let y : Real M := ⟨Y,fun z t => ((v z).mp t).1⟩
  refine ⟨y,?_⟩
  intro i
  have l : M.mem i.v y.v ↔ P i := (v i.v).trans (by rw [asN_v,and_iff_right i.ok])
  unfold bit
  rw [l]
  split <;> simp_all [Ne.symm nz]

end Brief824.Degree.ConeMachine
