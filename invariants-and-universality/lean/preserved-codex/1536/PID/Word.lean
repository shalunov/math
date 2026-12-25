import PID.Cyclic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Finite words in cyclic generators. Keep coefficients and cyclic orders
together as one countable alphabet. Read two letter positions per term. -/
namespace PIDVariant
noncomputable section
open scoped Cardinal Classical DirectSum
universe u
variable {R I Y : Type u} [CommRing R]

abbrev Bank (R Y : Type u) [CommRing R] := CSum (Prod.snd : Y × R → R)
abbrev Alphabet (R : Type u) := Option (R × R)

def includeSum (d : I → R) (e : I → Y) : CSum d →ₗ[R] Bank R Y :=
  cLift d (fun i => gen Prod.snd (e i,d i)) (fun i => gen_kill Prod.snd (e i,d i))

theorem include_gen (d : I → R) (e : I → Y) (i : I) :
    includeSum d e (gen d i) = gen Prod.snd (e i,d i) :=
  cLift_gen .. 

theorem include_split (d : I → R) (e : I → Y) (he : Function.Injective e) :
    ∃ p : Bank R Y →ₗ[R] CSum d, Function.LeftInverse p (includeSum d e) := by
  let g (j : Y × R) := if h : ∃ i, (e i,d i) = j then gen d h.choose else 0
  have hg (j : Y × R) : j.2 • g j = 0 := by
    unfold g
    split_ifs with h
    · exact (congrArg Prod.snd h.choose_spec) ▸ gen_kill d h.choose
    · exact smul_zero _
  let p := cLift Prod.snd g hg
  have H : p.comp (includeSum d e) = LinearMap.id := by
    apply cExt d
    intro i
    rw [LinearMap.comp_apply,include_gen]
    have h : ∃ k, (e k,d k) = (e i,d i) := ⟨i,rfl⟩
    have heq : h.choose = i := he (congrArg Prod.fst h.choose_spec)
    rw [show p (gen Prod.snd (e i,d i)) = g (e i,d i) from cLift_gen ..]
    simp only [g, dite_eq_left h,heq,LinearMap.id_apply]
  exact ⟨p,DFunLike.congr_fun H⟩

def evalList (d : I → R) (l : List (I × R)) : CSum d :=
  (l.map fun p => p.2 • gen d p.1).sum

theorem expand (d : I → R) : Function.Surjective (evalList d) := by
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact ⟨[],rfl⟩
  | of i z =>
    obtain ⟨r,rfl⟩ := (Ideal.span {d i}).mkQ_surjective z
    refine ⟨[(i,r)],?_⟩
    simp only [evalList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [gen, ← map_smul]
    change DirectSum.lof R I (fun j => Cyc (d j)) i (r • (Ideal.span {d i}).mkQ 1) = _
    rw [← map_smul,smul_eq_mul,mul_one]
    rfl
  | add x y hx hy =>
    obtain ⟨l,rfl⟩ := hx
    obtain ⟨m,rfl⟩ := hy
    exact ⟨l ++ m,by simp [evalList]⟩

theorem bank_size [Countable R] {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (hy : #Y ≤ b) :
    #(Bank R Y) ≤ b := by
  apply (Cardinal.mk_le_of_surjective (expand (Prod.snd : Y × R → R))).trans
  apply (Cardinal.mk_list_le_max _).trans
  have hr : #R ≤ b := Cardinal.mk_le_aleph0.trans hb
  simp only [Cardinal.mk_prod,Cardinal.lift_id]
  have h : b * b = b := Cardinal.mul_eq_self hb
  exact max_le hb ((mul_le_mul' ((mul_le_mul' hy hr).trans_eq h) hr).trans_eq h)

abbrev Tape (Y : Type u) := ℕ → Bool → Y

def write (m : Alphabet R → Y) : List ((Y × R) × R) → Tape Y
  | [], _, _ => m none
  | ((y,_),_) :: _, 0, false => y
  | ((_,d),r) :: _, 0, true => m (some (d,r))
  | _ :: w, n+1, t => write m w n t

omit [CommRing R] in
theorem write_inj (m : Alphabet R → Y) (hm : Function.Injective m) :
    Function.Injective (write m) := by
  intro l
  induction l with
  | nil =>
    rintro (_|⟨⟨⟨z,d⟩,r⟩,v⟩) h
    · rfl
    · exact absurd (hm (show m none = m (some (d,r)) from congrFun (congrFun h 0) true))
        (by simp)
  | cons p w ih =>
    obtain ⟨⟨y,d⟩,r⟩ := p
    rintro (_|⟨⟨⟨z,b⟩,c⟩,v⟩) h
    · exact absurd (hm (show m (some (d,r)) = m none from congrFun (congrFun h 0) true))
        (by simp)
    have hz : y = z := congrFun (congrFun h 0) false
    have he : (d,r) = (b,c) := Option.some.inj
      (hm (show m (some (d,r)) = m (some (b,c)) from congrFun (congrFun h 0) true))
    have hw := ih (show write m w = write m v from funext fun n => congrFun h (n+1))
    rw [hz,hw,(Prod.mk.inj he).1,(Prod.mk.inj he).2]

def read (m : Alphabet R → Y) (t : Tape Y) : Bank R Y :=
  if h : ∃ l, write m l = t then evalList Prod.snd h.choose else 0

theorem read_write (m : Alphabet R → Y) (hm : Function.Injective m) (l : List ((Y × R) × R)) :
    read m (write m l) = evalList Prod.snd l := by
  have h : ∃ k, write m k = write m l := ⟨l,rfl⟩
  rw [read, dite_eq_left h, write_inj m hm h.choose_spec]

def liftLetters (d : I → R) (e : I → Y) (l : List (I × R)) : List ((Y × R) × R) :=
  l.map (fun p => ((e p.1,d p.1),p.2))

theorem eval_lift (d : I → R) (e : I → Y) (l : List (I × R)) :
    evalList (Prod.snd : Y × R → R) (liftLetters d e l) = includeSum d e (evalList d l) := by
  induction l with
  | nil => simp [liftLetters,evalList]
  | cons p l ih =>
    simp only [liftLetters,evalList,List.map_cons,List.sum_cons,map_add,map_smul,include_gen] at ih ⊢
    rw [ih]

omit [CommRing R] in
theorem write_map {X : Type u} (d : I → R) (e : I → X) (m : Alphabet R → X) (f : X → Y)
    (l : List (I × R)) (n : ℕ) (k : Bool) :
    f (write m (liftLetters d e l) n k) =
      write (f ∘ m) (liftLetters d (f ∘ e) l) n k := by
  induction l generalizing n with
  | nil => rfl
  | cons p l ih =>
    cases n with
    | zero => cases k <;> rfl
    | succ n => exact ih n

#print axioms include_split
#print axioms bank_size
#print axioms read_write
end
end PIDVariant
