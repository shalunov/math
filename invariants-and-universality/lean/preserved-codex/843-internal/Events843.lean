import Play843
import ICBounds
open IU823FO IU16410 Classical
noncomputable section
namespace IU843FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
open IU842 (fn allY sub)

theorem def842 {P : M.obj → M.obj → Prop} (d : IU842.D₂ P)
    {Γ : Type u} {A : Ctx M Γ} {x y : Γ → M.obj} (dx : V A x) (dy : V A y) :
    D A (fun a => P (x a) (y a)) := by
  obtain ⟨n,p,φ,e⟩ := d.code
  exact (binaryD φ p dx dy).congr (fun _ => (e _ _).symm)

/-- An event sequence coded on omega by genuine Replacement. -/
theorem event_series (X : M.obj) (P : N M → M.obj → Prop)
    (df : ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {t : Γ → M.obj},
      Num A i → V A t → D A (fun a => P (i a) (t a))) :
    ∃ f, fn f (IU842.N M.omega) (allY X) ∧ ∀ (i : N M) b, IU842.G f i.v b →
       ∀ t, M.mem t b ↔ M.mem t X ∧ P i t := by
  let pred := fun x b => ∀ t, M.mem t b ↔ M.mem t X ∧ P (asN M x) t
  let event := fun x => pick M.empty (pred x)
  have dv : V (base M) event := by
    apply V.pick (r:=pred) (V.const _)
    unfold pred
    apply D.all
    apply D.iff
    · fd
    apply D.and
    · fd
    exact df (Num.norm (V.root M).up.up) (V.last _)
  have ev (i : N M) (t) : M.mem t (event i.v) ↔ M.mem t X ∧ P i t := by
    obtain ⟨a,ha⟩ := sep X (p:=P i) (df (Num.const i) (V.root M))
    have hi : pred i.v a := by unfold pred; rw [asN_v]; exact ha
    have he : event i.v = a :=
      pick_spec (p:=pred i.v) hi (fun z hz => M.ext _ _ fun u => (hz u).trans (hi u).symm)
    rw [he]
    exact ha t
  obtain ⟨f,hf⟩ := IU823FO.replace M.omega ((V.root M).ord dv)
  have edge (x y) : IU842.G f x y ↔ M.mem x M.omega ∧ y = event x := by
    rw [edge842,Sets.atPair,hf]
    constructor
    · rintro ⟨a,ha,eq⟩
      obtain ⟨rfl,h⟩ := op_inj (M:=M) eq
      exact ⟨ha,h⟩
    · rintro ⟨hx,rfl⟩
      exact ⟨_,hx,rfl⟩
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (hf _).mp hz
    let i : N M := ⟨x,hx⟩
    exact ⟨x,event x,hx,fun t ht => ((ev i t).mp ht).1,(op842 _ _ _).mpr rfl⟩
  · exact fun x hx => ⟨_,(edge _ _).mpr ⟨hx,rfl⟩,fun _ e => ((edge _ _).mp e).2⟩
  · intro i b hb
    rw [((edge _ _).mp hb).2]
    exact ev i

def digit (M : Model.{u}) (T t : M.obj) := decode M (read M T t)
def failure (M : Model.{u}) (X T : M.obj) (i k : N M) (b : M.obj) :=
  ∀ t, M.mem t b ↔ M.mem t X ∧ k < digit M T t i

theorem digitD {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {t : Γ → M.obj}
    (T : M.obj) (di : Num A i) (dt : V A t) :
    Num A (fun x => digit M T (t x) (i x)) := by
  unfold digit decode
  apply Num.pick
  unfold Row
  fd

theorem failureD {Γ : Type u} {A : Ctx M Γ} {i k : Γ → N M} {b : Γ → M.obj}
    (X T : M.obj) (di : Num A i) (dk : Num A k) (db : V A b) :
    D A (fun x => failure M X T (i x) (k x) (b x)) := by
  unfold failure
  apply D.all
  exact ((V.last _).mem db.up).iff (((V.last _).mem (V.const X)).and
    (dk.up.lt (digitD T di.up (V.last _))))

theorem failure_series (X T : M.obj) (i : N M) :
    ∃ f, fn f (IU842.N M.omega) (allY X) ∧
      (∀ (k : N M) b, IU842.G f k.v b → failure M X T i k b) ∧
      IU842.capSeq M.omega f M.empty ∧ IU842.shrinking f := by
  obtain ⟨f,hf,df⟩ := event_series X (fun k t => k < digit M T t i)
    (fun dk dt => dk.lt (digitD T (Num.const i) dt))
  refine ⟨f,hf,df,?_,?_⟩
  · intro t
    refine ⟨fun h => (M.empty_spec _ h).elim,fun h => ?_⟩
    let k := digit M T t i
    obtain ⟨b,hb⟩ := hf.val k.ok
    exact (ir k (((df k b hb t).mp (h _ _ k.ok hb)).2)).elim
  · intro j k b c jk jb kc t tc
    let u : N M := ⟨j,(hf.typed jb).1⟩
    let v : N M := ⟨k,(hf.typed kc).1⟩
    obtain ⟨ht,h⟩ := (df v c kc t).mp tc
    exact (df u b jb t).mpr ⟨ht,IU823FO.trans jk h⟩
end IU843FO
