import IU8111Compact
/-! The population count in a clopen name can be computed internally
from the finite mask alone. The two programs in the admissibility test
have literal finite instruction arrays and model-internal executions. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace IU8111
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {t v : Γ → Fn M}


def countStep (w i j : N M) := if look w i = 0 then j else S j
def ones (w : N M) := iter 0 (countStep w) (lo w)

theorem onesPC (o : Fn M) : Computes o ones :=
  open Computes in
    loop (s:=countStep) ident.left (kon 0)
      ((ident.left.look ident.right.left).ifz ident.right.right ident.right.right.succ)

def prefixSet (w n i : N M) := i < n ∧ look w i ≠ 0

theorem prefixSize (w n : N M) :
    Card (prefixSet w n) (iter 0 (countStep w) n) := by
  have h : Step (countStep w) := fun a c =>
    Num.cond (((Num.const w).look a).eq (Num.const 0)) c c.s
  apply D.ind (r:=fun m => Card (prefixSet w m) (iter 0 (countStep w) m)) _ _ _ n
  · let p := Num.norm (V.root M)
    let u := Num.norm (V.last (base M))
    apply cardD (P:=fun t => prefixSet w (asN M t))
    · exact (u.lt p.up).and (((Num.const w).look u).eq (Num.const 0)).neg
    · exact Num.iter (s:=fun _ => countStep w) (Num.const _) p
        (h u.up (Num.norm (V.last _)))
  · rw [iter_zero _ h]
    exact Card.zero (fun _ r => lt0 _ r.1)
  intro j ih
  rw [iter_succ _ h,countStep]
  split
  next z =>
    have e : prefixSet w (S j) = prefixSet w j := by
      funext i; apply propext
      exact ⟨fun r => ⟨(ltS.mp r.1).resolve_left fun t => r.2 (t.symm ▸ z),r.2⟩,
        fun r => ⟨trans r.1 (next _),r.2⟩⟩
    rwa [e]
  next z =>
    apply ih.insert (x:=j) (fun r => ir _ r.1)
    intro i
    refine ⟨fun r => ?_,?_⟩
    · rcases ltS.mp r.1 with e|l
      · exact .inr e
      · exact .inl ⟨l,r.2⟩
    · rintro (r|rfl)
      · exact ⟨trans r.1 (next _),r.2⟩
      exact ⟨next _,z⟩

theorem population {U : Real M} {n w : N M}
    (h : ExactMask w n (stage U 0 n)) : ones w = charge U 0 n := by
  have e : prefixSet w (lo w) = Hit U 0 n := funext fun i => propext (h i)
  have c := prefixSize w (lo w)
  rw [e] at c
  exact c.eq (hit_count U 0 n)

def OpenProgram (b U : Real M) :=
  ∃ (t : Fn M) (e : M.obj), Machine.Evaluates (bit b) e t ∧
    ∀ n, ExactMask (t n) n (stage U 0 n)

def MassProgram (b U : Real M) :=
  ∃ (d : Fn M) (e : M.obj), Machine.Evaluates (bit b) e d ∧
    ∀ k, Digit U k (d k)

theorem ce_program (b U : Real M) : CE b U ↔ OpenProgram b U := by
  constructor
  · rintro ⟨h,v,w⟩
    obtain ⟨e,t⟩ := (Machine.program_iff (bitIn b)).mp v.left
    exact ⟨_,e,t,fun n => (w n).1⟩
  rintro ⟨f,e,r,s⟩
  have v := (Machine.program_iff (bitIn b)).mpr ⟨e,r⟩
  refine ⟨_,v.pair ((onesPC _).ap v),fun n => ?_⟩
  rw [lo_cp,hi_cp]
  exact ⟨s n,population (s n)⟩

theorem admissible_program (b U : Real M) :
    Admissible b U ↔ OpenProgram b U ∧ MassProgram b U := by
  rw [Admissible,ce_program]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨d,v,h⟩
    obtain ⟨e,t⟩ := (Machine.program_iff (bitIn b)).mp v
    exact ⟨_,e,t,h⟩
  rintro ⟨d,e,r,s⟩
  exact ⟨d,(Machine.program_iff (bitIn b)).mpr ⟨e,r⟩,s⟩

/-- Extensionally stated relative c.e. openness. The witness is an
increasing clopen exhaustion by truth tables of depth n. The code U need
not itself be computable. -/
def Enumerates (b U : Real M) :=
  ∃ (f : Fn M), Computes (bit b) f ∧
    (∀ n w, Mask (f n) w → Level n w) ∧
    (∀ m n, m ≤ n → ∀ x, Banned (f m) x → Banned (f n) x) ∧
    ∀ x, OpenAt U 0 x ↔ ∃ n, Banned (f n) x

theorem ce_enumerates {b U : Real M} (h : CE b U) : Enumerates b U := by
  obtain ⟨g,r,s⟩ := h
  refine ⟨_,r.left,fun n w v => hit_level (((s n).1 w).mp v),?_,?_⟩
  · exact fun m n l x p => (((s n).1).bans (stageL _ _ _) x).mpr
      (stage_mono l x ((((s m).1).bans (stageL _ _ _) x).mp p))
  intro x
  rw [covered]
  exact exists_congr fun n => (((s n).1).bans (stageL _ _ _) x).symm

theorem enumerates_ce {b U : Real M} (h : Enumerates b U) :
    ∃ W : Real M, CE b W ∧ (∀ x, OpenAt W 0 x ↔ OpenAt U 0 x) := by
  obtain ⟨f,c,l,e,u⟩ := h
  let n := (Num.norm (V.root M)).hi
  obtain ⟨W,d⟩ := mark_set (fun _ w => Mask (f (lo w)) w)
    (maskD ((FnV.fixed c.1).call n.lo) n)
  have a (j : N M) (x : Real M) : stage W 0 j x ↔ Banned (f j) x := by
    constructor
    · rintro ⟨w,t,v,r⟩
      exact e _ _ t x ⟨w,(d _ _).mp v,r⟩
    rintro ⟨w,z,r⟩
    obtain ⟨y,rfl⟩ := l j w z
    exact ⟨_,by rw [Cyl,lo_tab]; exact refl _,(d _ _).mpr (by rw [Cyl,lo_tab]; exact z),r⟩
  refine ⟨W,(ce_program _ _).mpr ?_,fun x => ?_⟩
  · obtain ⟨code,r⟩ := (Machine.program_iff (bitIn b)).mp c
    refine ⟨_,code,r,fun j w => ⟨fun t => ?_,?_⟩⟩
    · obtain ⟨x,rfl⟩ := l j w t
      exact ⟨x,rfl,(a j x).mpr ⟨_,t,own _ _⟩⟩
    · rintro ⟨x,rfl,z⟩
      obtain ⟨w,v,p⟩ := (a j x).mp z
      obtain ⟨y,rfl⟩ := l j w v
      rw [← cyl_eq (agreeCyl p)]
      exact v
  rw [covered,u]
  exact exists_congr (fun i => a i x)

end IU8111
