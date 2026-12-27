import IU631Sequence

open IU823
open ZFSet (pair)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631
open scoped Classical
set_option maxHeartbeats 1000000
universe u v
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β} {n : ℕ}

variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ M} {b : Tag κ → ℕ} {w : U}

theorem finiteCode (i : Function.Injective B.c) (s : Finset β) :
    ∃ k, Num B k ∧ Set.InjOn k (↑s : Set β) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,Num.const 0,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨k,hk,inj⟩ := ih
    have d : D B (fun x => x = a) :=
      ((V.self B).eq (V.const (B.mem a))).congr (fun _ => i.eq_iff)
    refine ⟨_,Num.ite d (Num.const 0) hk.succ,?_⟩
    intro x hx y hy e
    simp only [Finset.mem_coe,Finset.mem_insert] at hx hy
    by_cases xa : x = a <;> by_cases ya : y = a <;> simp [xa,ya] at e ⊢
    exact inj (hx.resolve_left xa) (hy.resolve_left ya) e

def UncountableIn (B : Box Z β) := ∀ k, Num B k → ¬ Function.Injective k

theorem remainsInfinite (i : Function.Injective B.c) (unc : UncountableIn B)
    {S T : Set β} (hs : Full B S) (dt : D B (fun a => a ∈ T))
    {k : β → ℕ} (dk : Num B k) (inj : Set.InjOn k (S \ T)) : T.Infinite := by
  intro fin
  obtain ⟨l,dl,il⟩ := finiteCode i fin.toFinset
  rw [fin.coe_toFinset] at il
  let f := fun x => if x ∈ T then Nat.pair 0 (l x) else Nat.pair 1 (k x)
  have df : Num B f := Num.ite dt ((Num.const 0).pair dl) ((Num.const 1).pair dk)
  have j : Set.InjOn f S := by
    intro x hx y hy e
    by_cases xt : x ∈ T <;> by_cases yt : y ∈ T <;> simp [f,xt,yt,Nat.pair_eq_pair] at e
    · exact il xt yt e
    · exact inj ⟨hx,xt⟩ ⟨hy,yt⟩ e
  obtain ⟨e,v,ie,rfl⟩ := hs
  exact unc _ (df.comp (B:=B) (f:=e) v)
    (fun x y eq => ie (j ⟨x,rfl⟩ ⟨y,rfl⟩ eq))

theorem vIf {p : α → Prop} [DecidablePred p] {f g : α → β} (hp : D A p)
    (hf : V A (fun x => B.c (f x))) (hg : V A (fun x => B.c (g x))) :
    V A (fun x => B.c (if p x then f x else g x)) := by
  apply V.of_def (A:=A) (r:=fun x => if p x then f x else g x) B
  have a := (V.snd A B).eq (hf.up B)
  have c := (V.snd A B).eq (hg.up B)
  apply (((hp.up B).and a).or ((hp.not.up B).and c)).congr
  rintro ⟨x,y⟩
  by_cases k : p x <;> simp [k]

/-- Put the deleted points in one column of an internal increasing sequence and
move the original sequence to another. Only the image inside T is needed. -/
theorem discardSmall (unc : UncountableIn (K Z h)) {S T : Set (Tag κ)}
    (hs : Full (K Z h) S) (dt : D (K Z h) (fun a => a ∈ T))
    {k : Tag κ → ℕ} (dk : Num (K Z h) k) (inj : Set.InjOn k (S \ T)) :
    ∃ R, R ⊆ T ∧ Full (K Z h) R := by
  let B := K Z h
  obtain ⟨u,du,iu,ut⟩ := sequence dt (remainsInfinite (ki Z h) unc hs dt dk inj)
  have rel : D (B.prod (N Z)) (fun a => u a.2 = a.1) :=
    ((du.comp (r:=Prod.snd) (V.snd B (N Z))).eq (V.fst B (N Z))).congr
      (fun _ => (ki Z h).eq_iff)
  have dr : D B (fun x => x ∈ Set.range u) := D.some (A:=B) (N Z) rel
  let idx := fun x => if e : x ∈ Set.range u then e.choose else 0
  have atU (x) (hx : x ∈ Set.range u) : u (idx x) = x := by
    rw [show idx x = hx.choose from dite_eq_left hx]
    exact hx.choose_spec
  have di : Num B idx := by
    apply Num.of_def
    apply (rel.or ((dr.not.up (N Z)).and ((Num.last B).eq (Num.const 0)))).congr
    rintro ⟨x,j⟩
    change (u j = x ∨ x ∉ Set.range u ∧ j = 0) ↔ j = idx x
    by_cases hx : x ∈ Set.range u
    · rw [← show u j = u (idx x) ↔ j = idx x from iu.eq_iff, atU x hx]
      simp [hx]
    · have ne : u j ≠ x := fun eq => hx ⟨j,eq⟩
      rw [show idx x = 0 from dite_eq_right hx]
      simp [hx,ne]
  let a := fun x => u (Nat.pair 0 (idx x))
  let c := fun x => u (Nat.pair 1 (k x))
  have va : V B (fun x => B.c (a x)) :=
    du.comp (B:=B) (r:=fun x => Nat.pair 0 (idx x)) ((Num.const 0).pair di).v
  have vc : V B (fun x => B.c (c x)) :=
    du.comp (B:=B) (r:=fun x => Nat.pair 1 (k x)) ((Num.const 1).pair dk).v
  let g := fun x => if x ∈ T then (if x ∈ Set.range u then a x else x) else c x
  have vg : V B (fun x => B.c (g x)) :=
    vIf (B:=B) (f:=fun x => if x ∈ Set.range u then a x else x) (g:=c) dt
      (vIf (B:=B) (f:=a) (g:=id) dr va (V.self B)) vc
  have gt (x) : g x ∈ T := by
    unfold g
    split
    · split
      · exact ut _
      · assumption
    · exact ut _
  have j : Set.InjOn g S := by
    intro x hx y hy e
    have neq (z) (hz : z ∉ Set.range u) (i) : z ≠ u i := fun k => hz ⟨i,k.symm⟩
    unfold g at e
    split_ifs at e <;>
      first
      | exact e
      | exact (neq _ (by assumption) _ e).elim
      | exact (neq _ (by assumption) _ e.symm).elim
      | simp only [a,c,iu.eq_iff,Nat.pair_eq_pair] at e
    all_goals
      first
      | exact (Nat.zero_ne_one e.1).elim
      | exact (Nat.one_ne_zero e.1).elim
      | exact inj ⟨hx,by assumption⟩ ⟨hy,by assumption⟩ e.2
      | exact (atU x (by assumption)).symm.trans ((congrArg u e.2).trans (atU y (by assumption)))
  obtain ⟨e,v,ie,rfl⟩ := hs
  refine ⟨Set.range (g ∘ e),?_,g ∘ e,vg.comp (r:=e) v,?_,rfl⟩
  · rintro _ ⟨x,rfl⟩; exact gt _
  · exact fun x y eq => ie (j ⟨x,rfl⟩ ⟨y,rfl⟩ eq)

end IU631
