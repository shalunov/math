import YuJump

/-! One real fixed before x suffices to avoid each fixed internally
fair-null set. The choices of open names form a single graph of M. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}

variable {X U : Real M} {F : M.obj}

/-- The usual outer-null test by open covers on the internal dyadic grid. -/
def CoversAt (M : Model.{u}) (F : M.obj) (n : N M) (r : Real M) :=
  Cap r (S n) 1 ∧ ∀ y : Real M, M.mem y.v F → OpenAt r 0 y

def FairNull (M : Model.{u}) (F : M.obj) := ∀ n, ∃ r, CoversAt M F n r

theorem coversAtD (M : Model.{u}) (F : M.obj) : ChoiceDef M (CoversAt M F) := by
  intro Γ A n r a t
  apply D.and (capD t a.s (Num.const _))
  apply allR
  let y := RV.view (V.last A)
  exact (y.v.mem (V.const F)).imp (openD t.up (Num.const _) y)

theorem pack_null (dc : DC M) (h : FairNull M F) :
    ∃ B : Real M, Budget B ∧ ∀ r : Real M, M.mem r.v F → AllOpen B r := by
  obtain ⟨_,H,v,_,_⟩ := finite_choice_chain dc (coversAtD M F) h
  let U := fun i : N M => view M (read M H i.v)
  have t (i : N M) : CoversAt M F i (U i) := by
    obtain ⟨r,g,p⟩ := v.2 i
    unfold U; rwa [g,view_eq]
  let n := Num.norm (V.root M)
  obtain ⟨B,b⟩ := mark_set (fun i w => Mark (U i) 0 w)
    (markD (RV.view ((V.const H).rd n.lo.v)) (Num.const 0) n.hi)
  have e (i k : N M) : stage B i k = stage (U i) 0 k := by
    funext y
    unfold stage
    simp only [b]
  refine ⟨B,fun i k => ?_,fun r g i => ?_⟩
  · change stretch (size (stage B i k) k) _ ≤ _
    rw [e]
    exact (t i).1 k
  obtain ⟨w,m,c⟩ := (t i).2 r g
  exact ⟨w,(b _ _).mpr m,c⟩

def emitAll (B : Real M) (i : N M) :=
  if bit B (cp (lo i) (hi i)) = 0 then 0 else cp 1 (hi i)

theorem registers (B : Real M) : Enumerates (emitAll B) B := by
  intro j w
  simp only [emitAll,lo_cp,hi_cp]
  constructor
  · intro d
    exact ⟨w,by rw [bit_one.mpr d,ite_eq_right nz]⟩
  rintro ⟨t,e⟩
  split at e
  · exact (tagged_ne _ e).elim
  rename_i m
  have z := (cp_inj e).2
  subst w
  exact not_not.mp fun h => m (ite_eq_right h)

theorem emitAllPC (u : TLe U X) : Computes (bit X) (emitAll U) := by
  open Computes in
    exact (Computes.ap u (ident.left.pair ident.right)).ifz (kon 0)
      ((kon 1).pair ident.right)

theorem fixed_null (dc : DC M) (h : FairNull M F) :
    ∃ c : Real M, ∀ x, TLe c x → ∀ y, MartinLof x y → ¬M.mem y.v F := by
  obtain ⟨B,t,d⟩ := pack_null dc h
  refine ⟨B,fun x v y r m => ?_⟩
  obtain ⟨i,k⟩ := r _ _ (emitAllPC v) (registers B) t
  exact k (d y m i)

/-- On every set admitting a null certificate on one side, the cone
test is exact. This does not posit the invariant zero-one dichotomy. -/
theorem cone_test_of_null_side (dc : DC M) (g : Real M → Real M)
    (r : ∀ x, MartinLof x (g x)) (F G : M.obj)
    (e : ∀ y : Real M, M.mem y.v G ↔ ¬M.mem y.v F) :
    (FairNull M F → ¬ ∃ c : Real M, ∀ x, TLe c x → M.mem (g x).v F) ∧
    (FairNull M G → ∃ c : Real M, ∀ x, TLe c x → M.mem (g x).v F) := by
  constructor
  · rintro z ⟨b,h⟩
    obtain ⟨a,k⟩ := fixed_null dc z
    exact k _ (join_l a b) _ (r _) (h _ (join_r a b))
  intro z
  obtain ⟨a,k⟩ := fixed_null dc z
  exact ⟨a,fun x h => not_not.mp fun v => k x h _ (r x) ((e _).mpr v)⟩

end IU8114
